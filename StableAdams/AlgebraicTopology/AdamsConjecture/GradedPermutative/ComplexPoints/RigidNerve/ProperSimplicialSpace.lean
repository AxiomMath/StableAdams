module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic support for properness of simplicial spaces

* `degenUnion_zero`, `degenUnion_succ`: the actual degeneracy union `degenUnion` (over all proper epis) is
  empty in degree zero and is the union of the images of the elementary degeneracies `σ_j` in degree `m+1`
  (Mathlib's `eq_σ_comp_of_not_injective`);
* `NDRPair.pi`: regular NDR data for a finite product `∏ A_t ⊂ ∏ X_t` (zero function the finite supremum);
* `NDRPair.glue`: for a locally constant index `κ : Y → Q` and NDR data on `A q ⊂ X` for every `q`, NDR data on
  `{(x, y) | x ∈ A (κ y)} ⊂ X × Y` (componentwise, constant in `y`).
-/

universe u

open CategoryTheory Opposite Set Topology unitInterval StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.NDR

namespace StableAdams.AlgebraicPermutativeCategories

namespace Proper

section latch

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

/-- **In degree zero there are no proper degeneracies.** -/
theorem degenUnion_zero : degenUnion Z 0 = ∅ := by
  ext x
  simp only [degenUnion, mem_iUnion, mem_range, mem_empty_iff_false, iff_false, not_exists]
  intro α
  exact absurd α.lt (Nat.not_lt_zero _)

/-- **In degree `m + 1` the degeneracy union is the union of the images of the elementary
degeneracies.** -/
theorem degenUnion_succ (m : ℕ) :
    degenUnion Z (m + 1) = ⋃ j : Fin (m + 1), range (Z.map (SimplexCategory.σ j).op) := by
  ext x
  simp only [degenUnion, mem_iUnion, mem_range]
  constructor
  · rintro ⟨α, y, rfl⟩
    have hni : ¬ Function.Injective α.hom.toOrderHom := fun hi => by
      have h := Fintype.card_le_of_injective _ hi
      simp only [Fintype.card_fin, SimplexCategory.len_mk] at h
      have := α.lt
      omega
    obtain ⟨j, θ', hθ⟩ := SimplexCategory.eq_σ_comp_of_not_injective α.hom hni
    refine ⟨j, Z.map θ'.op y, ?_⟩
    rw [hθ, op_comp, Z.map_comp]
    rfl
  · rintro ⟨j, y, rfl⟩
    exact ⟨⟨m, Nat.lt_succ_self m, SimplexCategory.σ j, inferInstance⟩, y, rfl⟩

end latch

/-! ### Finite products of NDR pairs -/

section pi

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ t, TopologicalSpace (X t)] {A : ∀ t, Set (X t)}

/-- The finite supremum of the zero functions. -/
noncomputable def piU (D : ∀ t, NDRPair (A t)) (p : ∀ t, X t) : I :=
  Finset.univ.sup fun t => (D t).u (p t)

lemma le_piU (D : ∀ t, NDRPair (A t)) (p : ∀ t, X t) (t : ι) : (D t).u (p t) ≤ piU D p :=
  Finset.le_sup (f := fun t => (D t).u (p t)) (Finset.mem_univ t)

lemma piU_eq_zero (D : ∀ t, NDRPair (A t)) (p : ∀ t, X t) : piU D p = 0 ↔ ∀ t, p t ∈ A t := by
  constructor
  · intro h t
    refine ((D t).u_eq_zero_iff _).1 (le_antisymm ?_ (unitInterval.nonneg _))
    exact (le_piU D p t).trans h.le
  · intro h
    refine le_antisymm (Finset.sup_le fun t _ => ?_) (unitInterval.nonneg _)
    exact ((D t).u_eq_zero_iff _).2 (h t) |>.le

lemma continuous_finsetSup (D : ∀ t, NDRPair (A t)) (s : Finset ι) :
    Continuous fun p : ∀ t, X t => s.sup fun t => (D t).u (p t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using continuous_const
  | insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact ((D a).u.continuous.comp (continuous_apply a)).max ih

lemma continuous_piU (D : ∀ t, NDRPair (A t)) : Continuous (piU D) :=
  continuous_finsetSup D Finset.univ

/-- **Regular NDR data for a finite product.** -/
noncomputable def NDRPair.pi (D : ∀ t, NDRPair (A t)) : NDRPair (Set.pi univ A) where
  u := ⟨piU D, continuous_piU D⟩
  h := ⟨fun q t => (D t).h (q.1 t, q.2), continuous_pi fun t =>
    (D t).h.continuous.comp (((continuous_apply t).comp continuous_fst).prodMk continuous_snd)⟩
  preimage_zero := by
    ext p
    simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff, mem_pi, mem_univ, true_imp_iff]
    exact piU_eq_zero D p
  h_zero p := funext fun t => (D t).h_zero (p t)
  h_fix p hp s := funext fun t => (D t).h_fix (p t) (hp t (mem_univ t)) s
  h_mem p s hu hs t _ := (D t).h_mem (p t) s (lt_of_le_of_lt (le_piU D p t) hu) ((le_piU D p t).trans hs)

end pi

/-! ### Gluing over a locally constant index -/

section glue

variable {X Y Q : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q] [DiscreteTopology Q]
  {A : Q → Set X} (κ : C(Y, Q))

/-- **NDR data glued over a locally constant index.** -/
noncomputable def NDRPair.glue (D : ∀ q, NDRPair (A q)) : NDRPair {p : X × Y | p.1 ∈ A (κ p.2)} where
  u := ⟨fun p => (D (κ p.2)).u p.1, by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hU : ∀ᶠ p' in 𝓝 p, κ p'.2 = κ p.2 :=
      (κ.continuous.comp continuous_snd).continuousAt.eventually (isOpen_discrete {κ p.2} |>.mem_nhds rfl)
    exact (((D (κ p.2)).u.continuous.comp continuous_fst).continuousAt).congr
      (hU.mono fun p' hp' => by simp only [Function.comp_apply]; rw [hp'])⟩
  h := ⟨fun q => ((D (κ q.1.2)).h (q.1.1, q.2), q.1.2), by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hU : ∀ᶠ q' in 𝓝 q, κ q'.1.2 = κ q.1.2 :=
      (κ.continuous.comp (continuous_snd.comp continuous_fst)).continuousAt.eventually
        (isOpen_discrete {κ q.1.2} |>.mem_nhds rfl)
    refine (((D (κ q.1.2)).h.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)).continuousAt.congr (hU.mono fun q' hq' => ?_)
    simp only [Function.comp_apply]
    rw [hq']⟩
  preimage_zero := by
    ext p
    simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact (D (κ p.2)).u_eq_zero_iff p.1
  h_zero p := Prod.ext ((D (κ p.2)).h_zero p.1) rfl
  h_fix p hp s := Prod.ext ((D (κ p.2)).h_fix p.1 hp s) rfl
  h_mem p s hu hs := (D (κ p.2)).h_mem p.1 s hu hs

end glue

end Proper

end StableAdams.AlgebraicPermutativeCategories

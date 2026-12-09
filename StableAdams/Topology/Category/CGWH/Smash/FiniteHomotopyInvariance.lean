module

public import StableAdams.Topology.Category.CGWH.Smash.Finite
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.UniverseChange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite smash products of pointed homotopy equivalences
-/

open Topology CompactCoherentification unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

universe u

namespace SmashHtpy

variable {ι : Type} {X Y Z : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, TopologicalSpace (Z i)] {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} {z₀ : ∀ i, Z i}

/-- The tuple map on the k-products. -/
noncomputable def tupleK (f : ∀ i, C(X i, Y i)) : KProd X → KProd Y :=
  CompactCoherentification.map fun a i => f i (a i)

lemma continuous_tupleK (f : ∀ i, C(X i, Y i)) : Continuous (tupleK f) :=
  continuous_map_of_continuous (continuous_pi fun i => (f i).continuous.comp (continuous_apply i))

variable (x₀ y₀) in
/-- The smash `⋀ f_j` of based maps. -/
@[no_expose] noncomputable def smashMap (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i (x₀ i) = y₀ i) :
    C(KSmash X x₀, KSmash Y y₀) :=
  ⟨Quotient.map' (tupleK f) fun a b h => by
      rcases h with h | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      · exact Or.inl (by rw [show a = b from h])
      · exact Or.inr ⟨⟨i, by
            show f i (((CompactCoherentification.mk _).symm a) i) = y₀ i
            rw [show ((CompactCoherentification.mk _).symm a) i = x₀ i from hi, hf]⟩,
          ⟨j, by
            show f j (((CompactCoherentification.mk _).symm b) j) = y₀ j
            rw [show ((CompactCoherentification.mk _).symm b) j = x₀ j from hj, hf]⟩⟩,
    (continuous_tupleK f).quotient_map' _⟩

lemma smashMap_mk (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i (x₀ i) = y₀ i) (a : ∀ i, X i) :
    smashMap x₀ y₀ f hf (KSmash.mk X x₀ a) = KSmash.mk Y y₀ fun i => f i (a i) := (rfl)

/-- The smash of based maps is based. -/
lemma smashMap_base (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i (x₀ i) = y₀ i) :
    smashMap x₀ y₀ f hf (KSmash.mk X x₀ x₀) = KSmash.mk Y y₀ y₀ := by
  rw [smashMap_mk]; congr 1; funext i; exact hf i

/-- Homotopies of the k-product: a jointly continuous coordinate homotopy is continuous on
`𝐤(∏ Xᵢ) × I`, as this product is compactly generated. -/
lemma continuous_kHtpy [∀ i, T2Space (X i)] (h : (∀ i, X i) × I → ∀ i, X i) (hc : Continuous h) :
    Continuous fun p : KProd X × I => CompactCoherentification.mk _ (h ((CompactCoherentification.mk _).symm p.1, p.2)) := by
  have : UCompactlyGeneratedSpace.{u} (KProd X) := inferInstance
  have : UCompactlyGeneratedSpace.{u} (KProd X × I) := uCompactlyGeneratedSpace_prod
  refine continuous_from_uCompactlyGeneratedSpace _ fun S γ => ?_
  rw [continuous_rng_of_compactSpace]
  have : ((CompactCoherentification.mk (∀ i, X i)).symm ∘
      ((fun p : KProd X × I => CompactCoherentification.mk _ (h ((CompactCoherentification.mk _).symm p.1, p.2))) ∘ γ)) =
      h ∘ fun x => ((CompactCoherentification.mk (∀ i, X i)).symm (γ x).1, (γ x).2) := by
    funext x; rfl
  rw [this]
  exact hc.comp ((continuous_mk_symm.comp (continuous_fst.comp γ.continuous)).prodMk (continuous_snd.comp γ.continuous))

variable (x₀) in
/-- The simultaneous coordinate homotopy on the smash, for based homotopies `H_j`. -/
@[no_expose] noncomputable def smashHtpy [∀ i, T2Space (X i)] (H : ∀ i, C(X i × I, X i)) (hH : ∀ i s, H i (x₀ i, s) = x₀ i) :
    C(KSmash X x₀ × I, KSmash X x₀) := by
  let h : (∀ i, X i) × I → ∀ i, X i := fun p i => H i (p.1 i, p.2)
  have hc : Continuous h := continuous_pi fun i => (H i).continuous.comp
    (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  let G0 : KProd X × I → KSmash X x₀ := fun p =>
    Quotient.mk _ (CompactCoherentification.mk _ (h ((CompactCoherentification.mk _).symm p.1, p.2)))
  have hG0 : Continuous G0 := continuous_quotient_mk'.comp (continuous_kHtpy h hc)
  let G : KSmash X x₀ × I → KSmash X x₀ := fun p =>
    Quotient.liftOn p.1 (fun z => G0 (z, p.2)) fun a b hab => by
      apply Quotient.sound
      rcases hab with hab | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      · exact Or.inl (by rw [show a = b from hab])
      · refine Or.inr ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
        · show H i (((CompactCoherentification.mk _).symm a) i, p.2) = x₀ i
          rw [show ((CompactCoherentification.mk _).symm a) i = x₀ i from hi, hH]
        · show H j (((CompactCoherentification.mk _).symm b) j, p.2) = x₀ j
          rw [show ((CompactCoherentification.mk _).symm b) j = x₀ j from hj, hH]
  exact ⟨G, isQuotientMap_quotient_mk'.continuous_lift_prod_left (g := G) hG0⟩

lemma smashHtpy_mk [∀ i, T2Space (X i)] (H : ∀ i, C(X i × I, X i)) (hH : ∀ i s, H i (x₀ i, s) = x₀ i)
    (a : ∀ i, X i) (s : I) :
    smashHtpy x₀ H hH (KSmash.mk X x₀ a, s) = KSmash.mk X x₀ fun i => H i (a i, s) := (rfl)

/-- For based homotopy equivalences
`f_j : X_j ⟶ Y_j` of Hausdorff spaces with based inverses `g_j` and based inverse homotopies
`H_j : 1 ≃ g_j f_j`, `K_j : 1 ≃ f_j g_j`, the smash `⋀ f_j` of k-product smashes is a based homotopy
equivalence with inverse `⋀ g_j`; the inverse homotopies are the simultaneous coordinate homotopies
and fix the smash basepoint. -/
theorem finite_pointed_smash_homotopy_invariance [∀ i, T2Space (X i)] [∀ i, T2Space (Y i)]
    (f : ∀ i, C(X i, Y i)) (hf : ∀ i, f i (x₀ i) = y₀ i) (g : ∀ i, C(Y i, X i)) (hg : ∀ i, g i (y₀ i) = x₀ i)
    (H : ∀ i, C(X i × I, X i)) (hH0 : ∀ i x, H i (x, 0) = x) (hH1 : ∀ i x, H i (x, 1) = g i (f i x))
    (hHb : ∀ i s, H i (x₀ i, s) = x₀ i)
    (K : ∀ i, C(Y i × I, Y i)) (hK0 : ∀ i y, K i (y, 0) = y) (hK1 : ∀ i y, K i (y, 1) = f i (g i y))
    (hKb : ∀ i s, K i (y₀ i, s) = y₀ i) :
    smashMap x₀ y₀ f hf (KSmash.mk X x₀ x₀) = KSmash.mk Y y₀ y₀ ∧
    smashMap y₀ x₀ g hg (KSmash.mk Y y₀ y₀) = KSmash.mk X x₀ x₀ ∧
    (∃ Θ : C(KSmash X x₀ × I, KSmash X x₀), (∀ q, Θ (q, 0) = q) ∧
      (∀ q, Θ (q, 1) = smashMap y₀ x₀ g hg (smashMap x₀ y₀ f hf q)) ∧ (∀ s, Θ (KSmash.mk X x₀ x₀, s) = KSmash.mk X x₀ x₀) ∧
      ∀ a s, Θ (KSmash.mk X x₀ a, s) = KSmash.mk X x₀ fun i => H i (a i, s)) ∧
    (∃ Θ : C(KSmash Y y₀ × I, KSmash Y y₀), (∀ q, Θ (q, 0) = q) ∧
      (∀ q, Θ (q, 1) = smashMap x₀ y₀ f hf (smashMap y₀ x₀ g hg q)) ∧ (∀ s, Θ (KSmash.mk Y y₀ y₀, s) = KSmash.mk Y y₀ y₀) ∧
      ∀ b s, Θ (KSmash.mk Y y₀ b, s) = KSmash.mk Y y₀ fun i => K i (b i, s)) := by
  refine ⟨smashMap_base f hf, smashMap_base g hg, ⟨smashHtpy x₀ H hHb, fun q => ?_, fun q => ?_, fun s => ?_,
    fun a s => rfl⟩, ⟨smashHtpy y₀ K hKb, fun q => ?_, fun q => ?_, fun s => ?_, fun b s => rfl⟩⟩
  · induction q using Quotient.ind with | _ z => ?_
    show KSmash.mk X x₀ (fun i => H i (((CompactCoherentification.mk _).symm z) i, 0)) = _
    simp only [hH0]; rfl
  · induction q using Quotient.ind with | _ z => ?_
    show KSmash.mk X x₀ (fun i => H i (((CompactCoherentification.mk _).symm z) i, 1)) = _
    simp only [hH1]; rfl
  · show KSmash.mk X x₀ (fun i => H i (x₀ i, s)) = _
    simp only [hHb]
  · induction q using Quotient.ind with | _ z => ?_
    show KSmash.mk Y y₀ (fun i => K i (((CompactCoherentification.mk _).symm z) i, 0)) = _
    simp only [hK0]; rfl
  · induction q using Quotient.ind with | _ z => ?_
    show KSmash.mk Y y₀ (fun i => K i (((CompactCoherentification.mk _).symm z) i, 1)) = _
    simp only [hK1]; rfl
  · show KSmash.mk Y y₀ (fun i => K i (y₀ i, s)) = _
    simp only [hKb]

end SmashHtpy

end StableAdams.AlgebraicPermutativeCategories

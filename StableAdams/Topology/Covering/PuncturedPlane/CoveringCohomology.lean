module

public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Covering.ContractibleFactor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cohomology of covering spaces, and shears of punctured planes

`CovAcyc k B`: every covering space of `B` has vanishing `ConstCoh` in positive degrees.

* **`covAcyc_of_contractible`**: a contractible base (every covering of it is a product with a discrete fibre, `coverTriv`, so cohomology vanishes fibrewise);
* **`covAcyc_of_fibres`**: locality over a map to a discrete space;
* **`constCoh_cover_pair_eq_zero`**: if `T = U ∪ V` with `CovAcyc` for `U`, `V`, `U ∩ V`, every covering space of `T`
  has `H^{m+2} = 0`;
* `exists_shear`, `shearPunct`: a shear `z ↦ z + t · Im z` separates the real parts of finitely many distinct
  points, and maps the punctured plane homeomorphically onto the sheared punctured plane.
-/

noncomputable section

open CategoryTheory Set Topology unitInterval StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (k : Type) [Field k]

/-- **Every covering space of `B` has vanishing positive-degree cohomology.** -/
def CovAcyc (B : TopCat.{0}) : Prop :=
  ∀ (E : TopCat.{0}) (f : E → B), IsCoveringMap f →
    ∀ (m : ℕ) (c : ConstCoh.H k (TopCat.toSSet.obj E) (m + 1)), c = 0

/-- **A contractible base is cover-acyclic.** -/
theorem covAcyc_of_contractible (B : TopCat.{0}) [ContractibleSpace B] : CovAcyc k B := by
  intro E f hf m c
  obtain ⟨y, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic B).1 inferInstance
  let ct : C(I × B, B) := ⟨fun x => F (σ x.1, x.2),
    F.continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  have hc0 : ∀ w, ct (0, w) = y := fun w => by
    show F (σ 0, w) = y; rw [symm_zero, F.apply_one]; rfl
  have hc1 : ∀ w, ct (1, w) = w := fun w => by
    show F (σ 1, w) = w; rw [symm_one, F.apply_zero]; rfl
  let p : E → B × PUnit.{1} := fun e => (f e, PUnit.unit)
  have hp : IsCoveringMap p := hf.homeomorph_comp (Homeomorph.prodPUnit B).symm
  let Ψ := coverTriv hp y ct hc0 hc1
  have : DiscreteTopology (Fib0 p y) := (hf y).discreteTopology_fiber
  let κ : C(E, Fib0 p y) := ContinuousMap.snd.comp (Ψ.symm : C(E, B × Fib0 p y))
  refine eq_zero_of_fibres k κ c fun d => ?_
  have hmem : ∀ w, Ψ (w, d) ∈ κ ⁻¹' {d} := fun w => by
    show (Ψ.symm (Ψ (w, d))).2 = d; rw [Homeomorph.symm_apply_apply]
  let e : B ≃ₜ fibre κ d :=
    { toFun := fun w => ⟨Ψ (w, d), hmem w⟩
      invFun := fun x => (Ψ.symm x.1).1
      left_inv := fun w => by simp
      right_inv := fun x => Subtype.ext (by
        show Ψ ((Ψ.symm x.1).1, d) = x.1
        have hx : (Ψ.symm x.1).2 = d := x.2
        have hp : ((Ψ.symm x.1).1, d) = Ψ.symm x.1 := Prod.ext rfl hx.symm
        rw [hp, Homeomorph.apply_symm_apply])
      continuous_toFun := (Ψ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hmem
      continuous_invFun := continuous_fst.comp (Ψ.symm.continuous.comp continuous_subtype_val) }
  have : ContractibleSpace (fibre κ d) := e.symm.contractibleSpace
  exact H_succ_eq_zero_of_contractible k (fibre κ d) _

/-- **Cover-acyclicity is local over a map to a discrete space.** -/
theorem covAcyc_of_fibres {B : TopCat.{0}} {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (κ : C(B, D)) (h : ∀ d, CovAcyc k (fibre κ d)) : CovAcyc k B := by
  intro E f hf m c
  let κE : C(E, D) := κ.comp ⟨f, hf.continuous⟩
  refine eq_zero_of_fibres k κE c fun d => ?_
  have hcov : IsCoveringMap ((κ ⁻¹' {d}).restrictPreimage f) :=
    (hf.isCoveringMapOn.mono (subset_univ _)).isCoveringMap_restrictPreimage
  exact h d (fibre κE d) ((κ ⁻¹' {d}).restrictPreimage f) hcov m _

/-- Subsets inherit coverings by restriction. -/
lemma isCoveringMap_restrict {E B : TopCat.{0}} {f : E → B} (hf : IsCoveringMap f) (S : Set B) :
    IsCoveringMap (S.restrictPreimage f) :=
  (hf.isCoveringMapOn.mono (subset_univ _)).isCoveringMap_restrictPreimage

/-- **Mayer–Vietoris for covering spaces.** -/
theorem constCoh_cover_pair_eq_zero {T : TopCat.{0}} (U V : Set T) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (h1 : CovAcyc k (TopCat.of U)) (h2 : CovAcyc k (TopCat.of V))
    (h3 : CovAcyc k (TopCat.of (U ∩ V : Set T))) (E : TopCat.{0}) (f : E → T) (hf : IsCoveringMap f) (m : ℕ) :
    ∀ c : ConstCoh.H k (TopCat.toSSet.obj E) (m + 2), c = 0 := by
  refine constCoh_pair_eq_zero (f ⁻¹' U) (f ⁻¹' V) (hU.preimage hf.continuous) (hV.preimage hf.continuous)
    (by rw [← preimage_union, hUV, preimage_univ]) (m + 1) ?_ ?_ ?_
  · exact h1 (TopCat.of (f ⁻¹' U)) _ (isCoveringMap_restrict hf U) (m + 1)
  · exact h2 (TopCat.of (f ⁻¹' V)) _ (isCoveringMap_restrict hf V) (m + 1)
  · exact h3 (TopCat.of (f ⁻¹' U ∩ f ⁻¹' V : Set E)) _ (isCoveringMap_restrict hf (U ∩ V)) m

/-! ### Punctured planes -/

section punct

variable {n : ℕ} (a : Fin n → ℂ)

/-- The shear `z ↦ z + t · Im z`, a homeomorphism of `ℂ`. -/
def shear (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := z + ((t * z.im : ℝ) : ℂ)
  invFun w := w - ((t * w.im : ℝ) : ℂ)
  left_inv z := by simp
  right_inv w := by simp
  continuous_toFun := continuous_id.add (Complex.continuous_ofReal.comp
    (continuous_const.mul Complex.continuous_im))
  continuous_invFun := continuous_id.sub (Complex.continuous_ofReal.comp
    (continuous_const.mul Complex.continuous_im))

lemma shear_re (t : ℝ) (z : ℂ) : (shear t z).re = z.re + t * z.im := by simp [shear]

/-- **A shear separates the real parts of finitely many distinct points.** -/
theorem exists_shear (ha : Function.Injective a) :
    ∃ t : ℝ, Function.Injective fun j => (shear t (a j)).re := by
  classical
  let bad : Finset ℝ := (Finset.univ : Finset (Fin n × Fin n)).image fun p =>
    -((a p.1).re - (a p.2).re) / ((a p.1).im - (a p.2).im)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun j l hjl => ?_⟩
  by_contra hne
  simp only [shear_re] at hjl
  have hjl' : ((a j).re - (a l).re) + t * ((a j).im - (a l).im) = 0 := by linarith
  by_cases him : (a j).im - (a l).im = 0
  · rw [him, mul_zero, add_zero] at hjl'
    exact hne (ha (Complex.ext (by linarith) (by linarith)))
  · apply ht
    refine Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, ?_⟩
    field_simp
    linarith

/-- The shear maps the punctured plane homeomorphically onto the sheared punctured plane. -/
def shearPunct (t : ℝ) : TopCat.of (Punct a) ≃ₜ TopCat.of (Punct fun j => shear t (a j)) where
  toFun z := ⟨shear t z.1, fun j h => z.2 j ((shear t).injective h)⟩
  invFun w := ⟨(shear t).symm w.1, fun j h => w.2 j (by
    show w.1 = shear t (a j); rw [← h, Homeomorph.apply_symm_apply])⟩
  left_inv z := Subtype.ext ((shear t).symm_apply_apply z.1)
  right_inv w := Subtype.ext ((shear t).apply_symm_apply w.1)
  continuous_toFun := ((shear t).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((shear t).symm.continuous.comp continuous_subtype_val).subtype_mk _

end punct

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

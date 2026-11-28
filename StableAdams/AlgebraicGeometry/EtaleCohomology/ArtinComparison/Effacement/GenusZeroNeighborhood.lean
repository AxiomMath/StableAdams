module

public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Multisection
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restricting a multisection to a smaller base

For `O' ⊆ O ⊆ ℂ^m` and `D ⊆ ℂ^m × ℂ`:

* `restrictBaseMono`: `restrictBase D O'` is the part of `restrictBase D O` over `O'`;
* `restrictBase_mono_cov`, `restrictBase_mono_fin`: if the projection of `restrictBase D O` to `O`
  is a covering map, respectively has finite fibres, then so does the projection of
  `restrictBase D O'` to `O'`.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (ℓ : ℕ) [Fact ℓ.Prime]

section mono

variable {m : ℕ} {D : Set ((Fin m → ℂ) × ℂ)} {O O' : Set (Fin m → ℂ)}

/-- `restrictBase D O'` inside the part of `restrictBase D O` over `O'`. -/
def restrictBaseMono (hO : O' ⊆ O) :
    restrictBase D O' ≃ₜ (fun y : restrictBase D O => y.1.1) ⁻¹' (Subtype.val ⁻¹' O' : Set O) where
  toFun y := ⟨⟨(⟨y.1.1.1, hO y.1.1.2⟩, y.1.2), y.2⟩, y.1.1.2⟩
  invFun x := ⟨(⟨x.1.1.1.1, x.2⟩, x.1.1.2), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    · exact continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- `O'` as a subset of `O`. -/
def subMono (hO : O' ⊆ O) : O' ≃ₜ (Subtype.val ⁻¹' O' : Set O) where
  toFun o := ⟨⟨o.1, hO o.2⟩, o.2⟩
  invFun w := ⟨w.1.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem restrictBase_mono_cov (hO : O' ⊆ O) (hcov : IsCoveringMap (fun y : restrictBase D O => y.1.1)) :
    IsCoveringMap (fun y : restrictBase D O' => y.1.1) := by
  have h := ((hcov.restrictPreimage (Subtype.val ⁻¹' O' : Set O)).comp_homeomorph
    (restrictBaseMono hO)).homeomorph_comp (subMono hO).symm
  exact h

theorem restrictBase_mono_fin (hO : O' ⊆ O)
    (hfin : ∀ o, ((fun y : restrictBase D O => y.1.1) ⁻¹' {o}).Finite) :
    ∀ o, ((fun y : restrictBase D O' => y.1.1) ⁻¹' {o}).Finite := fun o => by
  have hinj : Function.Injective fun y : restrictBase D O' => ((restrictBaseMono hO y).1 : restrictBase D O) :=
    fun y₁ y₂ h => (restrictBaseMono hO).injective (Subtype.ext h)
  refine ((hfin ⟨o.1, hO o.2⟩).preimage hinj.injOn).subset fun y hy => ?_
  have hy' : y.1.1 = o := hy
  show (⟨y.1.1.1, hO y.1.1.2⟩ : O) = ⟨o.1, hO o.2⟩
  rw [hy']

end mono

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.CohomologyRing
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational cohomology from rational homology

Through the Kronecker pairing `H^n(K; ℚ) ≅ Hom(H_n(K; ℚ), ℚ)`: vanishing, finite-dimensionality
and ranks of rational cohomology follow from those of homology; a map injective on homology is
surjective on cohomology; and a homology class outside the image of a map is detected by a
cohomology class killed by that map.
-/

noncomputable section

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory

variable {K L : SSet.{0}} (n : ℕ)

/-- `H^n(K; ℚ) ≃ₗ Dual (H_n(K; ℚ))`. -/
def kronDual (K : SSet.{0}) : HQ K n ≃ₗ[ℚ] Module.Dual ℚ (HoQ K n) :=
  (kronQ K n).trans (ModuleCat.homLinearEquiv (S := ℚ))

theorem kronDual_apply (α : HQ K n) (a : HoQ K n) : kronDual n K α a = pairQ α a := rfl

theorem isZero_HQ_of (h : IsZero (HoQ K n)) : IsZero (HQ K n) := by
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  refine ⟨fun α β => cohomology_ext_of_pairQ fun a => ?_⟩
  rw [Subsingleton.elim a 0, pairQ, pairQ, map_zero, map_zero]

theorem HQ_eq_zero_of (h : IsZero (HoQ K n)) (α : HQ K n) : α = 0 := by
  have := ModuleCat.subsingleton_of_isZero (isZero_HQ_of n h)
  exact Subsingleton.elim _ _

theorem finite_HQ_of [FiniteDimensional ℚ (HoQ K n)] : FiniteDimensional ℚ (HQ K n) :=
  Module.Finite.equiv (kronDual n K).symm

theorem finrank_HQ_of [FiniteDimensional ℚ (HoQ K n)] :
    Module.finrank ℚ (HQ K n) = Module.finrank ℚ (HoQ K n) := by
  rw [(kronDual n K).finrank_eq, Subspace.dual_finrank_eq]

variable {n}

theorem kronDual_HQmap (f : K ⟶ L) (α : HQ L n) :
    kronDual n K (HQmap f n α) = (kronDual n L α).comp (HoMap f n).hom := by
  ext a
  rw [kronDual_apply, LinearMap.comp_apply, kronDual_apply, ← pairQ_push]

/-- **Injective on homology ⇒ surjective on cohomology.** -/
theorem HQmap_surjective_of_injective (f : K ⟶ L) (hf : Function.Injective (HoMap f n).hom) :
    Function.Surjective (HQmap f n).hom := by
  intro β
  obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective hf (kronDual n K β)
  refine ⟨(kronDual n L).symm φ, (kronDual n K).injective ?_⟩
  change kronDual n K (HQmap f n ((kronDual n L).symm φ)) = _
  rw [kronDual_HQmap, LinearEquiv.apply_symm_apply]
  exact hφ

/-- **Detection.** If `y` is not in the image of `f_*`, some class `ε` with `f^* ε = 0` pairs
nontrivially with `y`. -/
theorem exists_HQ_of_not_mem_range (f : K ⟶ L) (y : HoQ L n)
    (hy : y ∉ LinearMap.range (HoMap f n).hom) :
    ∃ ε : HQ L n, HQmap f n ε = 0 ∧ pairQ ε y ≠ 0 := by
  obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem hy
  refine ⟨(kronDual n L).symm φ, (kronDual n K).injective ?_, ?_⟩
  · rw [kronDual_HQmap, LinearEquiv.apply_symm_apply, map_zero]
    ext a
    exact hφ ⟨a, rfl⟩
  · rw [← kronDual_apply, LinearEquiv.apply_symm_apply]
    exact hφy

end StableAdams.ConnectiveComplexKTheory

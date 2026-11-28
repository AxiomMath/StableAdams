module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.PathComponentsFiniteType
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Auxiliary results on normal curves

* `exists_mul_eq_poly`: a nonzero element of a domain integral over `ℂ[t]` divides a nonzero
  polynomial.
* `preconnectedSpace_affPt`: the analytic space `AffPt A` of a domain `A` of finite type over
  `ℂ` is preconnected.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E₁ E₂ : Type} [TopologicalSpace E₁] [TopologicalSpace E₂]
  {p₁ : E₁ → ((↑S : Set ℂ)ᶜ : Set ℂ)} {p₂ : E₂ → ((↑S : Set ℂ)ᶜ : Set ℂ)}

variable {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

/-- A nonzero integral element of a domain divides a nonzero polynomial. -/
theorem exists_mul_eq_poly {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ[X] A]
    (hinj : Function.Injective (algebraMap ℂ[X] A)) {a : A} (ha : a ≠ 0) (hint : IsIntegral ℂ[X] a) :
    ∃ (b : A) (P₀ : ℂ[X]), P₀ ≠ 0 ∧ a * b = algebraMap ℂ[X] A P₀ := by
  obtain ⟨P₁, hP₁m, hP₁⟩ := hint
  have hP₁0 : P₁ ≠ 0 := hP₁m.ne_zero
  obtain ⟨P, hsplit, hndvd⟩ := P₁.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP₁0 0
  have h0 : P.coeff 0 ≠ 0 := by
    intro h
    apply hndvd
    rw [dvd_iff_isRoot, IsRoot.def, ← coeff_zero_eq_eval_zero, h]
  have hP : Polynomial.aeval a P = 0 := by
    have h1 : Polynomial.aeval a P₁ = 0 := hP₁
    rw [hsplit, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ ha)
  refine ⟨-(Polynomial.aeval a P.divX), P.coeff 0, h0, ?_⟩
  have hsplit' := Polynomial.X_mul_divX_add P
  rw [← hsplit', map_add, map_mul, aeval_X, aeval_C] at hP
  linear_combination (-1 : A) * hP

/-- **The analytic space of an affine complex domain is preconnected**. -/
theorem preconnectedSpace_affPt (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] : PreconnectedSpace (AffPt A) := by
  have : LocallyOfFiniteType (specOver A).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hpc := analyticPathComponents_lft (specOver A)
  have hirr : IrreducibleSpace (PrimeSpectrum A) := inferInstance
  have hpre : PreconnectedSpace (specOver A).left := by
    change PreconnectedSpace (PrimeSpectrum A)
    exact ⟨(IrreducibleSpace.isIrreducible_univ (PrimeSpectrum A)).2.isPreconnected⟩
  have hjoin : ∀ x y : Pt (specOver A).hom, Joined x y := by
    intro x y
    refine (hpc.2 x y).2 ?_
    rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hPt : PreconnectedSpace (Pt (specOver A).hom) := by
    by_cases hne : Nonempty (Pt (specOver A).hom)
    · have : PathConnectedSpace (Pt (specOver A).hom) := ⟨hne, hjoin⟩
      infer_instance
    · rw [not_nonempty_iff] at hne
      exact ⟨by rw [Set.univ_eq_empty_iff.2 hne]; exact isPreconnected_empty⟩
  have := hPt
  refine ⟨?_⟩
  rw [← (affPtHomeomorph A).symm.surjective.range_eq, ← image_univ]
  exact hPt.isPreconnected_univ.image _ (affPtHomeomorph A).symm.continuous.continuousOn

end Artin

end StableAdams.EtaleHomotopyType

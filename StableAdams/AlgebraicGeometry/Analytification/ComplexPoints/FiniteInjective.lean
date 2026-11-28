module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.WittVector.IsPoly
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points under finite injective maps

For `φ : A → B` an injective integral map of `ℂ`-algebras with `B` of finite type:

* **`comap_surjective`**: every point of `A` lifts to `B` (lying over, Zariski's lemma);
* **`isClosedMap_comap`**: if `φ` is finite and `A` of finite type, `AffPt B → AffPt A` is closed (a presentation of
  `A` composed with `φ` has proper coordinate map).
-/

noncomputable section

open MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- **Lying over for points.** -/
theorem comap_surjective [Algebra.FiniteType ℂ B] (φ : A →ₐ[ℂ] B) (hinj : Function.Injective φ)
    (hint : (φ : A →+* B).IsIntegral) : Function.Surjective (comap φ) := by
  intro χ
  let _ : Algebra A B := (φ : A →+* B).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hint⟩
  have : (RingHom.ker (χ : A →+* ℂ)).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun z => ⟨algebraMap ℂ A z, by simp⟩)
  have hker : RingHom.ker (algebraMap A B) ≤ RingHom.ker (χ : A →+* ℂ) := by
    intro a ha
    have : φ a = 0 := ha
    rw [hinj (this.trans (map_zero φ).symm), RingHom.mem_ker, map_zero]
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  obtain ⟨ψ, hψ⟩ := StableAdams.EtaleHomotopyType.Artin.exists_algHom_ker_eq Q
  refine ⟨ψ, AlgHom.ext fun a => ?_⟩
  have hmem : a - algebraMap ℂ A (χ a) ∈ RingHom.ker (χ : A →+* ℂ) := by
    simp [RingHom.mem_ker]
  rw [← hQc, Ideal.mem_comap, ← hψ, RingHom.mem_ker] at hmem
  have h2 : ψ (φ (a - algebraMap ℂ A (χ a))) = 0 := hmem
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at h2
  exact h2

/-- **Points under a finite map form a closed map.** -/
theorem isClosedMap_comap [Algebra.FiniteType ℂ A] (φ : A →ₐ[ℂ] B)
    (hfin : (φ : A →+* B).Finite) : IsClosedMap (comap φ) := by
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType ℂ A)
  have hfq : ((φ.comp q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin n) ℂ →+* B).Finite :=
    RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ hq)
  have hprop := isProperMap_coordMap hfq
  have hfac : coordMap (φ.comp q) = coordMap q ∘ comap φ := by
    funext χ i; rfl
  intro Z hZ
  have hinj := coordMap_injective q hq
  have : comap φ '' Z = coordMap q ⁻¹' (coordMap (φ.comp q) '' Z) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [hfac]; rfl⟩
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, hy, hinj ?_⟩
      rw [← hxy, hfac]; rfl
  rw [this]
  exact (hprop.isClosedMap Z hZ).preimage continuous_coordMap

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

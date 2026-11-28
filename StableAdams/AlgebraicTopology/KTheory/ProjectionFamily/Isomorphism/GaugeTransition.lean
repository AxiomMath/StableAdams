module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.UnitaryExtension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.Gauge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative gauges compare finite projection transitions

For two pairs of partial-isometry frames with the same source and target
projections, the second transition is the first transition multiplied by
the corresponding full unitary lower and upper relative gauges.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {p q : ProjectionFamily X (Fin n)}

/-- The exact full-matrix change-of-frame relation for two pairs of
partial-isometry frames. -/
theorem relative_transition_fullUnitary_change
    (eU₀ eU₁ eL₀ eL₁ : ProjectionIso p q) (x : X) :
    (eU₁.symm.trans eL₁).fullUnitaryMatrix x =
      (eL₀.symm.trans eL₁).fullUnitaryMatrix x *
        (eU₀.symm.trans eL₀).fullUnitaryMatrix x *
          ((eU₀.symm.trans eU₁).fullUnitaryMatrix x)ᴴ := by
  let A := (eU₀.symm.trans eU₁).fullUnitaryMatrix x
  let B := (eL₀.symm.trans eL₁).fullUnitaryMatrix x
  have hA : A * eU₀.hom x = eU₁.hom x :=
    relative_fullUnitary_mul_hom eU₀ eU₁ x
  have hB : B * eL₀.hom x = eL₁.hom x :=
    relative_fullUnitary_mul_hom eL₀ eL₁ x
  have hBC : B * (1 - q x) = 1 - q x :=
    fullUnitaryMatrix_mul_complement (eL₀.symm.trans eL₁) x
  have hAC : A * (1 - q x) = 1 - q x :=
    fullUnitaryMatrix_mul_complement (eU₀.symm.trans eU₁) x
  have hCA : (1 - q x) * Aᴴ = 1 - q x := by
    have h := congrArg Matrix.conjTranspose hAC
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, q.conjTranspose_eq x] using h
  change eL₁.hom x * (eU₁.hom x)ᴴ + (1 - q x) =
    B * (eL₀.hom x * (eU₀.hom x)ᴴ + (1 - q x)) * Aᴴ
  symm
  calc
    B * (eL₀.hom x * (eU₀.hom x)ᴴ + (1 - q x)) * Aᴴ
        = (B * eL₀.hom x) * ((eU₀.hom x)ᴴ * Aᴴ) + (1 - q x) := by
            rw [mul_add, add_mul, hBC, hCA]
            simp only [Matrix.mul_assoc]
    _ = (B * eL₀.hom x) * (A * eU₀.hom x)ᴴ + (1 - q x) := by
          rw [Matrix.conjTranspose_mul]
    _ = eL₁.hom x * (eU₁.hom x)ᴴ + (1 - q x) := by
          rw [hB, hA]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

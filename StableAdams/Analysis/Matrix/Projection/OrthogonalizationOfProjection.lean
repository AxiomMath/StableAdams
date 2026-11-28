module

public import StableAdams.Analysis.Matrix.Projection.Orthogonalization
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orthogonalization fixes Hermitian projection families

The nonnormal idempotent orthogonalization formula is the identity on an
already Hermitian projection. This identifies the exact selected Bott family
when its Riesz contour returns the selected Bott projection matrix.
-/

open scoped Matrix
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Orthogonalization fixes an already Hermitian idempotent matrix. -/
theorem orthogonalizedIdempotent_eq_of_isStarProjection
    (Q : Matrix κ κ ℂ) (hQ : IsStarProjection Q) :
    orthogonalizedIdempotent Q = Q := by
  have hstar : Qᴴ = Q := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hQ.isSelfAdjoint.star_eq
  have hmul : Q * Q = Q := hQ.isIdempotentElem.eq
  have hD : idempotentOrthogonalDenominator Q = 1 := by
    simp [idempotentOrthogonalDenominator, hstar]
  calc
    orthogonalizedIdempotent Q =
        (idempotentOrthogonalDenominator Q)⁻¹ * (Q * Qᴴ) := rfl
    _ = (1 : Matrix κ κ ℂ)⁻¹ * (Q * Q) := by rw [hD, hstar]
    _ = Q := by simp [hmul]

variable (X : Type*) [TopologicalSpace X]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

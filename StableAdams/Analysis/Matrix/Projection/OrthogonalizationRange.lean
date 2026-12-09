module

public import StableAdams.Analysis.Matrix.Projection.Orthogonalization
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Image preservation under finite idempotent orthogonalization

The algebraic idempotent and its Hermitian replacement act as identities on
each other's image. This is the finite image comparison needed by the
parametric clutching index.
-/

open scoped Matrix
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Hermitian replacement is the identity on the image of the source
idempotent. -/
theorem orthogonalizedIdempotent_mul_source
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    orthogonalizedIdempotent Q * Q = Q := by
  let D := idempotentOrthogonalDenominator Q
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (idempotentOrthogonalDenominator_isUnit Q)
  change (D⁻¹ * (Q * Qᴴ)) * Q = Q
  calc
    (D⁻¹ * (Q * Qᴴ)) * Q = D⁻¹ * (D * Q) := by
      rw [idempotentOrthogonalDenominator_mul Q hQ]
      simp only [mul_assoc]
    _ = Q := Matrix.nonsing_inv_mul_cancel_left D Q hdet

/-- The source idempotent is the identity on the image of its Hermitian
replacement. -/
theorem source_mul_orthogonalizedIdempotent
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    Q * orthogonalizedIdempotent Q = orthogonalizedIdempotent Q := by
  let D := idempotentOrthogonalDenominator Q
  letI : Invertible D := (idempotentOrthogonalDenominator_isUnit Q).invertible
  have hc : Commute Q (⅟D) :=
    (show Commute Q D from idempotentOrthogonalDenominator_commute Q hQ).invOf_right
  rw [Matrix.invOf_eq_nonsing_inv] at hc
  have hci : Q * D⁻¹ = D⁻¹ * Q := hc.eq
  change Q * (D⁻¹ * (Q * Qᴴ)) = D⁻¹ * (Q * Qᴴ)
  calc
    Q * (D⁻¹ * (Q * Qᴴ)) = (Q * D⁻¹) * (Q * Qᴴ) := by rw [mul_assoc]
    _ = (D⁻¹ * Q) * (Q * Qᴴ) := by rw [hci]
    _ = D⁻¹ * (Q * Qᴴ) := by
      calc
        (D⁻¹ * Q) * (Q * Qᴴ) = D⁻¹ * ((Q * Q) * Qᴴ) := by simp only [mul_assoc]
        _ = D⁻¹ * (Q * Qᴴ) := by rw [hQ]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Orthogonalization of a finite complex idempotent

An idempotent finite matrix need not be Hermitian. A positive definite
matrix associated to it provides an explicit continuous formula for the
orthogonal projection onto its image.
-/

open scoped ComplexOrder Matrix
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Positive denominator used to orthogonalize a finite idempotent. -/
def idempotentOrthogonalDenominator (Q : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  1 + (Q - Qᴴ) * (Q - Qᴴ)ᴴ

/-- The denominator is positive definite for every complex matrix. -/
theorem idempotentOrthogonalDenominator_posDef (Q : Matrix κ κ ℂ) :
    (idempotentOrthogonalDenominator Q).PosDef := by
  unfold idempotentOrthogonalDenominator
  exact Matrix.PosDef.add_posSemidef Matrix.PosDef.one
    (Matrix.posSemidef_self_mul_conjTranspose (Q - Qᴴ))

/-- The denominator has a matrix inverse, without normality assumptions. -/
theorem idempotentOrthogonalDenominator_isUnit (Q : Matrix κ κ ℂ) :
    IsUnit (idempotentOrthogonalDenominator Q) :=
  (idempotentOrthogonalDenominator_posDef Q).isUnit

/-- The denominator is Hermitian. -/
theorem idempotentOrthogonalDenominator_conjTranspose (Q : Matrix κ κ ℂ) :
    (idempotentOrthogonalDenominator Q)ᴴ = idempotentOrthogonalDenominator Q :=
  (idempotentOrthogonalDenominator_posDef Q).isHermitian.eq

omit [DecidableEq κ] in
private theorem conjTranspose_idempotent
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) : Qᴴ * Qᴴ = Qᴴ := by
  simpa using congrArg Matrix.conjTranspose hQ

/-- The denominator sends an idempotent to `Q Qᴴ Q`. -/
theorem idempotentOrthogonalDenominator_mul
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    idempotentOrthogonalDenominator Q * Q = Q * Qᴴ * Q := by
  have hQstar := conjTranspose_idempotent Q hQ
  unfold idempotentOrthogonalDenominator
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  noncomm_ring [hQ, hQstar]

/-- The denominator commutes with the idempotent. -/
theorem idempotentOrthogonalDenominator_commute
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    Q * idempotentOrthogonalDenominator Q =
      idempotentOrthogonalDenominator Q * Q := by
  have hQstar := conjTranspose_idempotent Q hQ
  unfold idempotentOrthogonalDenominator
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  noncomm_ring [hQ, hQstar]
  simp only [← mul_assoc, hQ, neg_one_smul]
  abel

/-- The denominator also commutes with the adjoint idempotent. -/
theorem idempotentOrthogonalDenominator_commute_conjTranspose
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    (idempotentOrthogonalDenominator Q) * Qᴴ =
      Qᴴ * idempotentOrthogonalDenominator Q := by
  have h := congrArg Matrix.conjTranspose
    (idempotentOrthogonalDenominator_commute Q hQ)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    idempotentOrthogonalDenominator_conjTranspose] using h

/-- The denominator commutes with the positive Gram matrix. -/
theorem idempotentOrthogonalDenominator_commute_gram
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    Commute (idempotentOrthogonalDenominator Q) (Q * Qᴴ) := by
  apply Commute.mul_right
  · exact (idempotentOrthogonalDenominator_commute Q hQ).symm
  · exact idempotentOrthogonalDenominator_commute_conjTranspose Q hQ

/-- The Gram matrix satisfies the key quadratic identity with the denominator. -/
theorem idempotentOrthogonalDenominator_mul_gram
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    idempotentOrthogonalDenominator Q * (Q * Qᴴ) =
      (Q * Qᴴ) * (Q * Qᴴ) := by
  calc
    idempotentOrthogonalDenominator Q * (Q * Qᴴ) =
        (idempotentOrthogonalDenominator Q * Q) * Qᴴ := by rw [mul_assoc]
    _ = (Q * Qᴴ * Q) * Qᴴ := by rw [idempotentOrthogonalDenominator_mul Q hQ]
    _ = (Q * Qᴴ) * (Q * Qᴴ) := by rw [mul_assoc]

private theorem idempotentOrthogonalDenominator_det_isUnit
    (Q : Matrix κ κ ℂ) :
    IsUnit (idempotentOrthogonalDenominator Q).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (idempotentOrthogonalDenominator_isUnit Q)

/-- The orthogonal projection onto the image of an idempotent matrix,
expressed through the positive denominator and its Gram matrix. -/
def orthogonalizedIdempotent (Q : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (idempotentOrthogonalDenominator Q)⁻¹ * (Q * Qᴴ)

private theorem orthogonalizedIdempotent_inv_commute_gram
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    (idempotentOrthogonalDenominator Q)⁻¹ * (Q * Qᴴ) =
      (Q * Qᴴ) * (idempotentOrthogonalDenominator Q)⁻¹ := by
  let D := idempotentOrthogonalDenominator Q
  letI : Invertible D := (idempotentOrthogonalDenominator_isUnit Q).invertible
  have hc : Commute (⅟D) (Q * Qᴴ) :=
    (idempotentOrthogonalDenominator_commute_gram Q hQ).invOf_left
  rw [Matrix.invOf_eq_nonsing_inv] at hc
  exact hc.eq

/-- Orthogonalization is idempotent for every finite matrix idempotent. -/
theorem orthogonalizedIdempotent_mul_self
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    orthogonalizedIdempotent Q * orthogonalizedIdempotent Q =
      orthogonalizedIdempotent Q := by
  let D := idempotentOrthogonalDenominator Q
  let G := Q * Qᴴ
  have hc : D⁻¹ * G = G * D⁻¹ :=
    orthogonalizedIdempotent_inv_commute_gram Q hQ
  have hG : D * G = G * G :=
    idempotentOrthogonalDenominator_mul_gram Q hQ
  have hdet : IsUnit D.det := idempotentOrthogonalDenominator_det_isUnit Q
  change (D⁻¹ * G) * (D⁻¹ * G) = D⁻¹ * G
  calc
    (D⁻¹ * G) * (D⁻¹ * G) = D⁻¹ * (D⁻¹ * (G * G)) := by
      calc
        (D⁻¹ * G) * (D⁻¹ * G) = (D⁻¹ * (G * D⁻¹)) * G := by simp only [mul_assoc]
        _ = (D⁻¹ * (D⁻¹ * G)) * G := by rw [← hc]
        _ = D⁻¹ * (D⁻¹ * (G * G)) := by simp only [mul_assoc]
    _ = D⁻¹ * (D⁻¹ * (D * G)) := by rw [hG]
    _ = D⁻¹ * G := by rw [Matrix.nonsing_inv_mul_cancel_left D G hdet]

/-- Orthogonalization is self-adjoint for every finite matrix idempotent. -/
theorem orthogonalizedIdempotent_conjTranspose
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    (orthogonalizedIdempotent Q)ᴴ = orthogonalizedIdempotent Q := by
  have hc := orthogonalizedIdempotent_inv_commute_gram Q hQ
  unfold orthogonalizedIdempotent
  calc
    ((idempotentOrthogonalDenominator Q)⁻¹ * (Q * Qᴴ))ᴴ =
        (Q * Qᴴ) * (idempotentOrthogonalDenominator Q)⁻¹ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_nonsing_inv,
            idempotentOrthogonalDenominator_conjTranspose]
    _ = (idempotentOrthogonalDenominator Q)⁻¹ * (Q * Qᴴ) := hc.symm

/-- Orthogonalization yields a genuine finite Hermitian projection. -/
theorem orthogonalizedIdempotent_isStarProjection
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    IsStarProjection (orthogonalizedIdempotent Q) := by
  apply isStarProjection_iff'.2
  constructor
  · exact orthogonalizedIdempotent_mul_self Q hQ
  · rw [Matrix.star_eq_conjTranspose]
    exact orthogonalizedIdempotent_conjTranspose Q hQ

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

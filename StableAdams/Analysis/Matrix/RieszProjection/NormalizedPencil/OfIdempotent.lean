module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The circle pencil of an idempotent matrix

The normalized pencil `1 + (z - 1) Q` of an idempotent complex matrix has
inverse `1 + (z⁻¹ - 1) Q` whenever `z ≠ 0`. This is the elementary algebra
behind the normalization of the finite spectral index on a projection class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem idempotentPencil_mul_inverse
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) (z : ℂ) (hz : z ≠ 0) :
    (1 + (z - 1) • Q) * (1 + (z⁻¹ - 1) • Q) = 1 := by
  have hzin : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  calc
    (1 + (z - 1) • Q) * (1 + (z⁻¹ - 1) • Q) =
        1 + ((z - 1) + (z⁻¹ - 1) + (z - 1) * (z⁻¹ - 1)) • Q := by
          simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
            Matrix.mul_smul, hQ, smul_smul]
          module
    _ = 1 := by
      have hs : (z - 1) + (z⁻¹ - 1) + (z - 1) * (z⁻¹ - 1) = 0 := by
        calc
          (z - 1) + (z⁻¹ - 1) + (z - 1) * (z⁻¹ - 1) = z * z⁻¹ - 1 := by ring
          _ = 0 := by rw [hzin]; ring
      rw [hs]
      simp

private theorem idempotentPencil_inverse_mul
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) (z : ℂ) (hz : z ≠ 0) :
    (1 + (z⁻¹ - 1) • Q) * (1 + (z - 1) • Q) = 1 := by
  have hzin : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  calc
    (1 + (z⁻¹ - 1) • Q) * (1 + (z - 1) • Q) =
        1 + ((z⁻¹ - 1) + (z - 1) + (z⁻¹ - 1) * (z - 1)) • Q := by
          simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
            Matrix.mul_smul, hQ, smul_smul]
          module
    _ = 1 := by
      have hs : (z⁻¹ - 1) + (z - 1) + (z⁻¹ - 1) * (z - 1) = 0 := by
        calc
          (z⁻¹ - 1) + (z - 1) + (z⁻¹ - 1) * (z - 1) = z⁻¹ * z - 1 := by ring
          _ = 0 := by rw [hzin]; ring
      rw [hs]
      simp

/-- The normalized circle pencil of an idempotent matrix has an explicit
matrix inverse at every nonzero scalar. -/
theorem idempotentPencil_isUnit
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) (z : ℂ) (hz : z ≠ 0) :
    IsUnit (1 + (z - 1) • Q) := by
  let P : Matrix κ κ ℂ := 1 + (z - 1) • Q
  let R : Matrix κ κ ℂ := 1 + (z⁻¹ - 1) • Q
  have hPR : P * R = 1 := idempotentPencil_mul_inverse Q hQ z hz
  have hRP : R * P = 1 := idempotentPencil_inverse_mul Q hQ z hz
  exact ⟨⟨P, R, hPR, hRP⟩, rfl⟩

/-- The explicit inverse is the matrix inverse used by normalized pencils. -/
theorem idempotentPencil_inv
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) (z : ℂ) (hz : z ≠ 0) :
    (1 + (z - 1) • Q)⁻¹ = 1 + (z⁻¹ - 1) • Q := by
  exact Matrix.inv_eq_right_inv (idempotentPencil_mul_inverse Q hQ z hz)

/-- Applying the inverse pencil to its idempotent coefficient leaves the
single scalar pole `z⁻¹ Q`. -/
theorem idempotentPencil_inv_mul_coefficient
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) (z : ℂ) (hz : z ≠ 0) :
    (1 + (z - 1) • Q)⁻¹ * Q = z⁻¹ • Q := by
  rw [idempotentPencil_inv Q hQ z hz]
  simp [add_mul, hQ]
  module

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spectral contour formula on an idempotent coefficient

For the normalized pencil of a projection, the Riesz integral is that
projection. This verifies the normalization required for a left inverse to
external Bott multiplication independently of any sphere K-group calculation.
-/

open scoped Matrix.Norms.Operator

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The actual matrix-valued Riesz contour integral of the normalized pencil
is the initial idempotent matrix. -/
theorem idempotentPencil_riesz_integral_eq
    (Q : Matrix κ κ ℂ) (hQ : Q * Q = Q) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(0, 1), (1 + (z - 1) • Q)⁻¹ * Q) = Q := by
  have hc : (∮ z in C(0, 1), (1 + (z - 1) • Q)⁻¹ * Q) =
      ∮ z in C(0, 1), z⁻¹ • Q := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    apply idempotentPencil_inv_mul_coefficient Q hQ z
    intro hzero
    subst z
    simp at hz
  rw [hc, circleIntegral.integral_smul_const]
  have hi : (∮ z in C(0, 1), z⁻¹) = 2 * (Real.pi : ℂ) * Complex.I := by
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) (by norm_num)
  rw [hi, smul_smul]
  have hcne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [inv_mul_cancel₀ hcne]
  exact one_smul ℂ Q

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

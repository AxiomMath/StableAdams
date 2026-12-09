module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Endpoints
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A complex phase path for finite matrix involutions

A complex phase rotates the identity to a scalar multiple of an arbitrary
complex matrix involution. Its explicit inverse exists at every time.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A phase path from the identity to `i • W`. -/
def involutionPhase (W : Matrix ι ι ℂ) (t : unitInterval) : Matrix ι ι ℂ :=
  rotationCos t • 1 + (Complex.I * rotationSin t) • W

/-- The explicit inverse of the complex phase path. -/
def involutionPhaseInverse (W : Matrix ι ι ℂ) (t : unitInterval) :
    Matrix ι ι ℂ :=
  rotationCos t • 1 - (Complex.I * rotationSin t) • W

private theorem involutionPhase_scalar_identity (t : unitInterval) :
    rotationCos t * rotationCos t -
      (Complex.I * rotationSin t) * (Complex.I * rotationSin t) = 1 := by
  have hI : (Complex.I * rotationSin t) * (Complex.I * rotationSin t) =
      -(rotationSin t * rotationSin t) := by
    calc
      _ = (Complex.I * Complex.I) * (rotationSin t * rotationSin t) := by ring
      _ = -(rotationSin t * rotationSin t) := by simp
  simpa only [hI, sub_neg_eq_add] using
    rotationCos_mul_self_add_rotationSin_mul_self t

/-- The phase and its explicit inverse multiply to the identity. -/
theorem involutionPhase_mul_inverse (W : Matrix ι ι ℂ) (hW : W * W = 1)
    (t : unitInterval) :
    involutionPhase W t * involutionPhaseInverse W t = 1 := by
  let c := rotationCos t
  let z := Complex.I * rotationSin t
  have hz : c * c - z * z = 1 := involutionPhase_scalar_identity t
  change (c • 1 + z • W) * (c • 1 - z • W) = 1
  calc
    (c • 1 + z • W) * (c • 1 - z • W) =
        (c * c - z * z) • (1 : Matrix ι ι ℂ) := by
      simp only [add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, hW]
      module
    _ = 1 := by rw [hz]; simp

/-- The inverse also multiplies the phase to the identity. -/
theorem involutionPhase_inverse_mul (W : Matrix ι ι ℂ) (hW : W * W = 1)
    (t : unitInterval) :
    involutionPhaseInverse W t * involutionPhase W t = 1 := by
  let c := rotationCos t
  let z := Complex.I * rotationSin t
  have hz : c * c - z * z = 1 := involutionPhase_scalar_identity t
  change (c • 1 - z • W) * (c • 1 + z • W) = 1
  calc
    (c • 1 - z • W) * (c • 1 + z • W) =
        (c * c - z * z) • (1 : Matrix ι ι ℂ) := by
      simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, hW]
      module
    _ = 1 := by rw [hz]; simp

/-- Every point of the complex phase path is invertible. -/
theorem involutionPhase_isUnit (W : Matrix ι ι ℂ) (hW : W * W = 1)
    (t : unitInterval) : IsUnit (involutionPhase W t) := by
  exact isUnit_iff_exists_inv.mpr
    ⟨involutionPhaseInverse W t, involutionPhase_mul_inverse W hW t⟩

omit [Fintype ι] in
@[simp] theorem involutionPhase_zero (W : Matrix ι ι ℂ) :
    involutionPhase W 0 = 1 := by
  simp [involutionPhase]

omit [Fintype ι] in
@[simp] theorem involutionPhase_one (W : Matrix ι ι ℂ) :
    involutionPhase W 1 = Complex.I • W := by
  simp [involutionPhase]

omit [Fintype ι] in
@[simp] theorem involutionPhaseInverse_zero (W : Matrix ι ι ℂ) :
    involutionPhaseInverse W 0 = 1 := by
  simp [involutionPhaseInverse]

omit [Fintype ι] in
@[simp] theorem involutionPhaseInverse_one (W : Matrix ι ι ℂ) :
    involutionPhaseInverse W 1 = -Complex.I • W := by
  simp [involutionPhaseInverse, neg_smul]

/-- Conjugating at the phase endpoint is exactly conjugating by the
underlying involution; the two scalar phase factors cancel. -/
theorem involutionPhase_conjugation_one
    (W F : Matrix ι ι ℂ) :
    involutionPhase W 1 * F * involutionPhaseInverse W 1 = W * F * W := by
  rw [involutionPhase_one, involutionPhaseInverse_one]
  calc
    (Complex.I • W) * F * (-Complex.I • W) =
        (Complex.I * -Complex.I) • (W * F * W) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm Complex.I (-Complex.I)]
    _ = W * F * W := by
      have h : Complex.I * -Complex.I = 1 := by simp
      rw [h]
      simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

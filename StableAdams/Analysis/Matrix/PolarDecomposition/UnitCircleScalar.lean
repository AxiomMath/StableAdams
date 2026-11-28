module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Polar normalization commutes with a unit-circle scalar monomial

The unit-modulus scalar cancels in the positive Gram matrix, so the polar
factor retains the scalar monomial exactly.  This algebraic identity is the
bridge from clearing Laurent exponents to multiplying genuine clutch loops.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix

private theorem circlePower_star_mul (z : Circle) (r : ℕ) :
    star ((z : ℂ) ^ r) * (z : ℂ) ^ r = 1 := by
  have hz : star (z : ℂ) * (z : ℂ) = 1 := by
    simp [← Circle.coe_inv_eq_conj]
  rw [star_pow, ← mul_pow, hz, one_pow]

/-- A scalar circle monomial factors exactly out of finite polar
normalization. No normality assumption on the matrix is needed. -/
theorem polarUnitary_circlePower_smul {n : ℕ}
    (z : Circle) (r : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    polarUnitary ((z : ℂ) ^ r • A) =
      (z : ℂ) ^ r • polarUnitary A := by
  have hgram : (((z : ℂ) ^ r • A)ᴴ) * ((z : ℂ) ^ r • A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_smul, smul_mul_smul]
    rw [circlePower_star_mul]
    simp
  unfold polarUnitary
  rw [hgram, Matrix.smul_mul]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

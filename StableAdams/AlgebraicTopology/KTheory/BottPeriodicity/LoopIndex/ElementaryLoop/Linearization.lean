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
# A two-block linearization of a projection loop

For an idempotent `P`, the degree-one polynomial `P + z(1-P)` has a
linearized block pencil. Its value at one has an explicit inverse, and its
normalized coefficient is lower triangular with diagonal `1-P` and zero.
This is the finite algebra needed to calculate the Laurent spectral index
of the elementary loop `z⁻¹ P + (1-P)`.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value at one of the linearized pencil for `P + z(1-P)`. -/
def elementaryProjectionBlockAtOne (P : Matrix ι ι ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks P (1 - P) (-1) 1

/-- The explicit inverse of the block pencil's value at one. -/
def elementaryProjectionBlockInverse (P : Matrix ι ι ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 1 (-(1 - P)) 1 P

/-- The coefficient of `z` in the linearized pencil. -/
def elementaryProjectionBlockLeading (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 0 (-1) 0

/-- The normalized coefficient calculated by multiplying the inverse at
one by the leading coefficient. -/
def elementaryProjectionBlockNormalized (P : Matrix ι ι ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks (1 - P) 0 (-P) 0

private theorem complement_mul_idempotent (P : Matrix ι ι ℂ)
    (hP : P * P = P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP, sub_self]

/-- The displayed block matrices are right inverses for idempotent `P`. -/
theorem elementaryProjectionBlockAtOne_mul_inverse
    (P : Matrix ι ι ℂ) (hP : P * P = P) :
    elementaryProjectionBlockAtOne P * elementaryProjectionBlockInverse P = 1 := by
  have hpm : P * (P - 1) = 0 := by
    rw [mul_sub, mul_one, hP, sub_self]
  have hqp := complement_mul_idempotent P hP
  simp [elementaryProjectionBlockAtOne, elementaryProjectionBlockInverse,
    Matrix.fromBlocks_multiply, hpm, hqp]

/-- The ordinary matrix inverse is the displayed block inverse. -/
theorem elementaryProjectionBlockAtOne_inv
    (P : Matrix ι ι ℂ) (hP : P * P = P) :
    (elementaryProjectionBlockAtOne P)⁻¹ = elementaryProjectionBlockInverse P := by
  exact Matrix.inv_eq_right_inv (elementaryProjectionBlockAtOne_mul_inverse P hP)

/-- The explicit inverse times the linearized leading coefficient is a
lower triangular normalized coefficient. -/
theorem elementaryProjectionBlockInverse_mul_leading
    (P : Matrix ι ι ℂ) :
    elementaryProjectionBlockInverse P * elementaryProjectionBlockLeading ι =
      elementaryProjectionBlockNormalized P := by
  simp [elementaryProjectionBlockInverse, elementaryProjectionBlockLeading,
    elementaryProjectionBlockNormalized, Matrix.fromBlocks_multiply]

/-- The normalized coefficient has complement and zero on its diagonal. -/
theorem elementaryProjectionBlock_normalized_coefficient
    (P : Matrix ι ι ℂ) (hP : P * P = P) :
    (elementaryProjectionBlockAtOne P)⁻¹ * elementaryProjectionBlockLeading ι =
      elementaryProjectionBlockNormalized P := by
  rw [elementaryProjectionBlockAtOne_inv P hP,
    elementaryProjectionBlockInverse_mul_leading]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

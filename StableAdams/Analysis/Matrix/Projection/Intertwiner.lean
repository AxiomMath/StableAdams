module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Algebraic intertwiner for finite complex projections

For two orthogonal projections `p` and `q`, the matrix
`q p + (1-q)(1-p)` carries the image of `p` to the image of `q`.
It is the identity when the projections coincide.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix

variable {n : ℕ}

/-- The standard algebraic intertwiner from a projection `p` to `q`. -/
def projectionIntertwiner (p q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  q * p + (1 - q) * (1 - p)

private theorem one_sub_mul_proj (p : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsStarProjection p) : (1 - p) * p = 0 := by
  rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]

private theorem proj_mul_one_sub (p : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsStarProjection p) : p * (1 - p) = 0 := by
  rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]

/-- At an equal pair, the projection intertwiner is the identity. -/
theorem projectionIntertwiner_self (p : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsStarProjection p) : projectionIntertwiner p p = 1 := by
  have hp2 := hp.isIdempotentElem.eq
  have hcompl : (1 - p) * (1 - p) = 1 - p := by
    calc
      (1 - p) * (1 - p) = 1 - p - p * (1 - p) := by noncomm_ring
      _ = 1 - p := by rw [proj_mul_one_sub p hp, sub_zero]
  simp only [projectionIntertwiner, hp2, hcompl]
  abel

/-- The intertwiner commutes with the two projections in the appropriate
sense: it carries `p`-vectors to `q`-vectors. -/
theorem projectionIntertwiner_mul (p q : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    projectionIntertwiner p q * p = q * projectionIntertwiner p q := by
  have hpp := hp.isIdempotentElem.eq
  have hqq := hq.isIdempotentElem.eq
  calc
    projectionIntertwiner p q * p = q * p := by
      simp only [projectionIntertwiner, add_mul, mul_assoc, hpp,
        one_sub_mul_proj p hp, mul_zero, add_zero]
    _ = q * projectionIntertwiner p q := by
      simp only [projectionIntertwiner, mul_add, ← mul_assoc, hqq,
        proj_mul_one_sub q hq, zero_mul, add_zero]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

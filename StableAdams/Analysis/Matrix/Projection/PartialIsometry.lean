module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Support identities for rectangular complex partial isometries

These identities are the algebraic input for a continuous rotation homotopy
between stabilized projection families.  The finite-dimensional complex
positivity theorem detects a zero matrix from its adjoint-square.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped ComplexOrder Matrix

/-- If `vᴴv = p` for a star projection `p`, then `v` vanishes on the
orthogonal complement of `p`. -/
theorem rectangular_mul_sourceProjection {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (v : Matrix κ ι ℂ)
    (p : Matrix ι ι ℂ) (hp : IsStarProjection p)
    (hvp : vᴴ * v = p) : v * p = v := by
  have hzero : vᴴ * v * (1 - p) = 0 := by
    rw [hvp]
    exact hp.mul_one_sub_self
  have hzero' : v * (1 - p) = 0 :=
    (Matrix.conjTranspose_mul_self_mul_eq_zero v (1 - p)).mp hzero
  rw [Matrix.mul_sub, Matrix.mul_one] at hzero'
  exact (sub_eq_zero.mp hzero').symm

/-- The target projection of a complex rectangular partial isometry acts as
the identity on that partial isometry. -/
theorem targetProjection_mul_rectangular {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : Matrix κ ι ℂ)
    (q : Matrix κ κ ℂ) (hq : IsStarProjection q)
    (hvq : v * vᴴ = q) : q * v = v := by
  have hqadj : qᴴ = q := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hq.isSelfAdjoint.star_eq
  have h : vᴴ * q = vᴴ :=
    rectangular_mul_sourceProjection vᴴ q hq (by
      rw [Matrix.conjTranspose_conjTranspose]
      exact hvq)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hqadj]
    using congrArg Matrix.conjTranspose h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

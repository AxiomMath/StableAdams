module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.MatrixCoefficients
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Shifting finite matrix Laurent expressions to ordinary polynomials

A common monomial clears every negative exponent. On the circle this
monomial is nowhere zero, so the resulting ordinary matrix polynomial
remains pointwise invertible whenever the Laurent expression is.
-/

open scoped Matrix.Norms.Operator

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- A common downward shift bounded by the absolute values of all exponents. -/
def matrixLaurentShift (a : ℤ →₀ C(X, Matrix ι ι ℂ)) : ℕ :=
  a.support.sup Int.natAbs

/-- Evaluate a finite polynomial with continuous matrix coefficients on
    the circle. The same coefficients will be evaluated at arbitrary complex
    points in the block-pencil construction. -/
def matrixPolynomialCircleEval
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) : C(X × Circle, Matrix ι ι ℂ) :=
  b.sum fun k B => matrixLaurentMonomial X (k : ℤ) B

@[simp] theorem matrixPolynomialCircleEval_apply
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    matrixPolynomialCircleEval X b p =
      b.sum (fun k B => (p.2 : ℂ) ^ k • B p.1) := by
  simp [matrixPolynomialCircleEval, matrixLaurentMonomial, Finsupp.sum,
    circlePower]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

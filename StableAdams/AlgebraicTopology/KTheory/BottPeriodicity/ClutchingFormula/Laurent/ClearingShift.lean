module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.ScalarPowerLoop
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Finsupp
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitCircleScalar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The genuine clutch correction for a Laurent clearing monomial

Clearing a Laurent matrix polynomial by `z^r` multiplies its polar loop by
the scalar rank-n power loop.  The actual adjointed clutch K₀ class therefore
acquires `r` external Bott products of the full rank-n class. This matches
the independently checked finite spectral shift law.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {n : ℕ}

/-- If one invertible loop is a scalar circle power times another, their
literal polar unitary loops differ by the genuine scalar unitary power. -/
theorem matrixLoopPolarOnCircleOne_power_eq
    (F G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (r : ℕ) (h : ∀ p : X × Circle, G p = (p.2 : ℂ) ^ r • F p) :
    matrixLoopPolarOnCircleOne G hG =
      parametricUnitaryProductLoop
        (parametricScalarPowerLoop (X := X) (n := n) r)
        (matrixLoopPolarOnCircleOne F hF) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change polarUnitary (G (p.1, complexCircleToCircleOne.symm p.2)) =
    (parametricScalarPowerLoop (X := X) (n := n) r p).1 *
      polarUnitary (F (p.1, complexCircleToCircleOne.symm p.2))
  rw [h (p.1, complexCircleToCircleOne.symm p.2),
    polarUnitary_circlePower_smul]
  rw [parametricScalarPowerLoop_apply]
  simp only [Matrix.smul_mul, Matrix.one_mul]

variable [CompactSpace X]

/-- Multiplication by one natural scalar circle power adds its external
full-rank Bott class to the actual reduced adjointed clutch class. -/
theorem matrixLoopPolarOnCircleOne_power_reducedKZero
    (F G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (r : ℕ) (h : ∀ p : X × Circle, G p = (p.2 : ℂ) ^ r • F p) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (matrixLoopPolarOnCircleOne G hG))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      r • bottExternalTransform X (fullFamily X n).toKZero +
        ((parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop (matrixLoopPolarOnCircleOne F hF))).toKZero -
            (fullFamily (X × SphereTwo) n).toKZero) := by
  have heq := matrixLoopPolarOnCircleOne_power_eq F G hF hG r h
  have hprod := parametricLoopSphereProjection_adjoint_product_reducedKZero
    (parametricScalarPowerLoop (X := X) (n := n) r)
    (matrixLoopPolarOnCircleOne F hF)
  rw [parametricScalarPowerLoop_reducedKZero] at hprod
  simpa only [heq] using hprod

/-- The actual polar loop of the ordinary polynomial obtained by clearing
a Laurent matrix polynomial at any sufficiently large monomial shift. -/
def matrixLaurentClearedPolarLoop
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (r : ℕ) (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    C(X × CircleOne, UnitaryMatrices n) :=
  matrixLoopPolarOnCircleOne
    (matrixPolynomialCircleEval X
      (matrixLaurentPolynomialCoefficientsAtShift X a r))
    (matrixPolynomialCircleEval_unit_of_block X
      (matrixLaurentPolynomialCoefficientsAtShift X a r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr ha))

/-- The finite Laurent clearing shift has exactly the scalar Bott correction
on the actual adjointed hemisphere clutch class. -/
theorem matrixLaurentClearedPolarLoop_reducedKZero
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (r : ℕ) (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLaurentClearedPolarLoop a r hr ha))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      r • bottExternalTransform X (fullFamily X n).toKZero +
        ((parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha))).toKZero -
            (fullFamily (X × SphereTwo) n).toKZero) := by
  exact matrixLoopPolarOnCircleOne_power_reducedKZero
    (matrixLaurentEval X a)
    (matrixPolynomialCircleEval X
      (matrixLaurentPolynomialCoefficientsAtShift X a r))
    ha
    (matrixPolynomialCircleEval_unit_of_block X
      (matrixLaurentPolynomialCoefficientsAtShift X a r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr ha))
    r (matrixLaurentPolynomialCoefficientsAtShift_eval X a r hr)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

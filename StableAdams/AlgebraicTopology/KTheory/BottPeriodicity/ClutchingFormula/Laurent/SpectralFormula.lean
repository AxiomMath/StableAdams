module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.Finsupp
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.ReductionToPolynomial
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.SpectralFormula
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Laurent adjointed clutch equals the corrected negative spectral Bott class

Clear negative powers by one scalar circle monomial, apply the polynomial
spectral-clutch equation to the cleared boundary, and cancel the genuine
scalar full-rank clutch contribution against the corrected index.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X]
  [LocallyCompactSpace X] [CompactSpace X]
variable {n : ℕ}

/-- The exact finite Laurent adjointed polar-clutch/spectral-index formula. -/
theorem matrixLaurentAdjointPolarClutch_reducedKZero
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (ha : ∀ p, IsUnit (matrixLaurentEval X a p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha))).toKZero -
      (fullFamily (X × SphereTwo) n).toKZero =
    bottExternalTransform X (-matrixLaurentSpectralIndex X a ha) := by
  let r := matrixLaurentShift X a
  have hr : matrixLaurentShift X a ≤ r := le_rfl
  let b := matrixLaurentPolynomialCoefficientsAtShift X a r
  have hp : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p) :=
    matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr ha
  have hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p) :=
    matrixPolynomialCircleEval_unit_of_block X b hp
  have hCleared := matrixPolynomialAdjointPolarClutch_reducedKZero b hb hp
  have hLaurent :=
    matrixLaurentPolarClutch_reducedKZero_eq_negativeBottSpectral_of_cleared
      a r hr ha hCleared
  simpa only [map_neg] using hLaurent

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

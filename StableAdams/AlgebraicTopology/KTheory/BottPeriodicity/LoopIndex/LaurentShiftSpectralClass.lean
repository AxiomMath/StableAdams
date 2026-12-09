module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentCommonShift
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppDegreeIndependence
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.PadShift
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentShiftSucc
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectral K₀ correction under a Laurent clearing shift

Increasing the chosen Laurent clearing exponent by one prepends exactly one
zero to the advertised polynomial coefficients. The genuine spectral class
therefore increases by the full trivial matrix-index class. This is the
correction needed to compare different Laurent clearing shifts.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentShiftSpectralClassMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- One additional Laurent clearing shift adds the genuine K₀ class of the
full trivial coefficient space. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_succ_spectralKZero
    (a : ℤ →₀ C(X, Matrix ι ι ℂ)) (r : ℕ)
    (hr : matrixLaurentShift X a ≤ r)
    (hua : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p)) :
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X a (r + 1))
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a (r + 1)
        (le_trans hr (Nat.le_succ r)) hua) =
    (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero +
      matrixPolynomialBlockPencilSpectralKZero X
        (matrixLaurentPolynomialCoefficientsAtShift X a r)
        (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr hua) := by
  let b := matrixLaurentPolynomialCoefficientsAtShift X a r
  let c := matrixLaurentPolynomialCoefficientsAtShift X a (r + 1)
  let d := max (matrixPolynomialDegreeBound X b) (matrixPolynomialDegreeBound X c)
  have hbd : matrixPolynomialDegreeBound X b ≤ d := le_max_left _ _
  have hcd : matrixPolynomialDegreeBound X c ≤ d + 1 :=
    le_trans (le_max_right _ _) (Nat.le_succ d)
  let ub := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr hua
  let uc := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a (r + 1)
    (le_trans hr (Nat.le_succ r)) hua
  let hb := matrixPolynomialCircleEval_unit_of_block X b ub
  let hc := matrixPolynomialCircleEval_unit_of_block X c uc
  let ab := matrixPolynomialGradedCoefficients X b d
  let hab := matrixPolynomialGradedCoefficients_unit X b d hbd hb
  have heq : matrixPolynomialGradedCoefficients X c (d + 1) =
      gradedMatrixPolynomialShift X ab :=
    matrixLaurentPolynomialGradedCoefficients_succ_eq_shift X a r d hr
  calc
    matrixPolynomialBlockPencilSpectralKZero X c uc =
      matrixPolynomialGradedSpectralKZero X c (d + 1) hcd hc :=
        (matrixPolynomialGradedSpectralKZero_eq_native X c uc (d + 1) hcd).symm
    _ = gradedMatrixBlockPencilSpectralKZero X
          (gradedMatrixPolynomialShift X ab)
          (gradedMatrixPolynomialShift_unit X ab hab) := by
        exact gradedMatrixBlockPencilSpectralKZero_congr X
          (matrixPolynomialGradedCoefficients X c (d + 1))
          (gradedMatrixPolynomialShift X ab) heq
          (matrixPolynomialGradedCoefficients_unit X c (d + 1) hcd hc)
          (gradedMatrixPolynomialShift_unit X ab hab)
    _ = (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero +
          gradedMatrixBlockPencilSpectralKZero X ab hab :=
        gradedMatrixBlockPencil_shift_spectralKZero X ab hab
    _ = (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero +
          matrixPolynomialBlockPencilSpectralKZero X b ub := by
        exact congrArg
          (fun z : KZeroSpace X =>
            (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero + z)
          (matrixPolynomialGradedSpectralKZero_eq_native X b ub d hbd)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

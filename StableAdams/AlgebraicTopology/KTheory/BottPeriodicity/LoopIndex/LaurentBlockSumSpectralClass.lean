module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentCommonShift
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentBlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.BlockSum
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.CircleEvaluation
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentBlockSumShift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Genuine finite Riesz spectral additivity after one common Laurent shift

Clear all three Laurent supports with the same monomial. At a common
advertised grade, the shifted diagonal polynomial and the diagonal of
the two shifted polynomials have exactly the same circle evaluation. The
checked graded spectral homotopy theorem identifies their Riesz classes.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]
variable {m n : ℕ}

local instance diagonalShiftMatrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- Genuine finite polynomial spectral classes add after clearing a
Laurent diagonal sum and both components by a common monomial. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_diagonal_spectralKZero
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (r : ℕ)
    (hra : matrixLaurentShift X a ≤ r)
    (hrb : matrixLaurentShift X b ≤ r)
    (hrc : matrixLaurentShift X
      (matrixLaurentDiagonalCoefficientsOp X a b) ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hb : ∀ p : X × Circle, IsUnit (matrixLaurentEval X b p)) :
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (matrixLaurentDiagonalCoefficientsOp X a b) r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X
        (matrixLaurentDiagonalCoefficientsOp X a b) r hrc
        (matrixLaurentDiagonalCoefficientsOp_unit X a b ha hb)) =
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X a r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hra ha) +
    matrixPolynomialBlockPencilSpectralKZero X
      (matrixLaurentPolynomialCoefficientsAtShift X b r)
      (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X b r hrb hb) := by
  let c := matrixLaurentDiagonalCoefficientsOp X a b
  let hc := matrixLaurentDiagonalCoefficientsOp_unit X a b ha hb
  let pa := matrixLaurentPolynomialCoefficientsAtShift X a r
  let pb := matrixLaurentPolynomialCoefficientsAtShift X b r
  let pc := matrixLaurentPolynomialCoefficientsAtShift X c r
  let ua := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hra ha
  let ub := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X b r hrb hb
  let uc := matrixLaurentPolynomialCoefficientsAtShift_blockUnit X c r hrc hc
  let d := max (matrixPolynomialDegreeBound X pc)
    (max (matrixPolynomialDegreeBound X pa) (matrixPolynomialDegreeBound X pb))
  have hdc : matrixPolynomialDegreeBound X pc ≤ d := le_max_left _ _
  have hda : matrixPolynomialDegreeBound X pa ≤ d :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hdb : matrixPolynomialDegreeBound X pb ≤ d :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  let A := matrixPolynomialGradedCoefficients X pa d
  let B := matrixPolynomialGradedCoefficients X pb d
  let C := matrixPolynomialGradedCoefficients X pc d
  let D := gradedMatrixPolynomialBlockSum X A B
  let hA := matrixPolynomialGradedCoefficients_unit X pa d hda
    (matrixPolynomialCircleEval_unit_of_block X pa ua)
  let hB := matrixPolynomialGradedCoefficients_unit X pb d hdb
    (matrixPolynomialCircleEval_unit_of_block X pb ub)
  let hC := matrixPolynomialGradedCoefficients_unit X pc d hdc
    (matrixPolynomialCircleEval_unit_of_block X pc uc)
  let hD := gradedMatrixPolynomialBlockSum_unit X A B hA hB
  have hEval : ∀ p : X × Circle,
      finiteMatrixPolynomialEval (fun j => C j p.1) (p.2 : ℂ) =
        finiteMatrixPolynomialEval (fun j => D j p.1) (p.2 : ℂ) := by
    intro p
    calc
      finiteMatrixPolynomialEval (fun j => C j p.1) (p.2 : ℂ) =
          matrixPolynomialCircleEval X pc p :=
        (matrixPolynomialCircleEval_eq_graded X pc d hdc p).symm
      _ = blockSum (matrixPolynomialCircleEval X pa p)
            (matrixPolynomialCircleEval X pb p) :=
        matrixLaurentPolynomialCoefficientsAtShift_diagonal_eval X a b r
          hra hrb hrc p
      _ = blockSum
            (finiteMatrixPolynomialEval (fun j => A j p.1) (p.2 : ℂ))
            (finiteMatrixPolynomialEval (fun j => B j p.1) (p.2 : ℂ)) := by
        rw [matrixPolynomialCircleEval_eq_graded X pa d hda p,
          matrixPolynomialCircleEval_eq_graded X pb d hdb p]
      _ = finiteMatrixPolynomialEval (fun j => D j p.1) (p.2 : ℂ) := by
        change blockSum
            (finiteMatrixPolynomialEval (fun j => A j p.1) (p.2 : ℂ))
            (finiteMatrixPolynomialEval (fun j => B j p.1) (p.2 : ℂ)) =
          finiteMatrixPolynomialEval
            (fun j => blockSum (A j p.1) (B j p.1)) (p.2 : ℂ)
        exact (finiteMatrixPolynomialEval_blockSum
          (fun j => A j p.1) (fun j => B j p.1) (p.2 : ℂ)).symm
  change matrixPolynomialBlockPencilSpectralKZero X pc uc =
    matrixPolynomialBlockPencilSpectralKZero X pa ua +
      matrixPolynomialBlockPencilSpectralKZero X pb ub
  calc
    matrixPolynomialBlockPencilSpectralKZero X pc uc =
        gradedMatrixBlockPencilSpectralKZero X C hC :=
      (matrixPolynomialGradedSpectralKZero_eq_native X pc uc d hdc).symm
    _ = gradedMatrixBlockPencilSpectralKZero X D hD :=
      gradedMatrixBlockPencilSpectralKZero_eq_of_circleEval_eq
        X C D hC hD hEval
    _ = gradedMatrixBlockPencilSpectralKZero X A hA +
          gradedMatrixBlockPencilSpectralKZero X B hB :=
      gradedMatrixBlockPencilSpectralKZero_diagonal X A B hA hB
    _ = matrixPolynomialBlockPencilSpectralKZero X pa ua +
          matrixPolynomialBlockPencilSpectralKZero X pb ub := by
      exact congrArg₂ (· + ·)
        (matrixPolynomialGradedSpectralKZero_eq_native X pa ua d hda)
        (matrixPolynomialGradedSpectralKZero_eq_native X pb ub d hdb)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

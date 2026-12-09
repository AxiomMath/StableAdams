module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentBlockSum
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentCommonShift
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite diagonal polynomial and common Laurent shift evaluation

The diagonal of two finite graded polynomial evaluations is exactly the
polynomial evaluation of their coefficientwise diagonal sum. Clearing a
Laurent diagonal sum by one common monomial gives the corresponding block
sum of the two cleared polynomial circle evaluations.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

/-- Evaluation of an advertised-grade coefficientwise diagonal finite
matrix polynomial splits into the two finite polynomial evaluations. -/
theorem finiteMatrixPolynomialEval_blockSum
    {d m n : ℕ}
    (a : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (b : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) :
    finiteMatrixPolynomialEval (fun j => blockSum (a j) (b j)) z =
      blockSum (finiteMatrixPolynomialEval a z)
        (finiteMatrixPolynomialEval b z) := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [finiteMatrixPolynomialEval, blockSum, Matrix.reindex_apply,
      Matrix.fromBlocks, Matrix.sum_apply, Matrix.smul_apply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] {m n : ℕ}

local instance matrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- One common Laurent clearing monomial takes a coefficientwise diagonal
Laurent loop to the exact diagonal of the two cleared polynomial circles. -/
theorem matrixLaurentPolynomialCoefficientsAtShift_diagonal_eval
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (r : ℕ)
    (ha : matrixLaurentShift X a ≤ r)
    (hb : matrixLaurentShift X b ≤ r)
    (hc : matrixLaurentShift X
      (matrixLaurentDiagonalCoefficientsOp X a b) ≤ r)
    (p : X × Circle) :
    matrixPolynomialCircleEval X
      (matrixLaurentPolynomialCoefficientsAtShift X
        (matrixLaurentDiagonalCoefficientsOp X a b) r) p =
    blockSum
      (matrixPolynomialCircleEval X
        (matrixLaurentPolynomialCoefficientsAtShift X a r) p)
      (matrixPolynomialCircleEval X
        (matrixLaurentPolynomialCoefficientsAtShift X b r) p) := by
  rw [matrixLaurentPolynomialCoefficientsAtShift_eval X
      (matrixLaurentDiagonalCoefficientsOp X a b) r hc,
    matrixLaurentPolynomialCoefficientsAtShift_eval X a r ha,
    matrixLaurentPolynomialCoefficientsAtShift_eval X b r hb,
    matrixLaurentEval_diagonal_apply]
  exact (blockSum_smul ((p.2 : ℂ) ^ r)
    (matrixLaurentEval X a p) (matrixLaurentEval X b p)).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

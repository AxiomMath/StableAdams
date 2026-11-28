module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentIndex
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentBlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentBlockSumSpectralClass
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Diagonal additivity of the corrected finite Laurent spectral class

The common clearing shift contributes one full trivial class per matrix
axis. This full class splits under a finite block sum, cancelling the
matching two spectral classes and yielding additivity of the corrected
Laurent index.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {m n : ℕ}

local instance diagonalCorrectionMatrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

private theorem trivial_toMatrixSection_eq_one (k : ℕ) :
    (ProjectionFamily.trivial X (Fin k)).toMatrixSection = 1 := by
  ext i j x
  change (1 : Matrix (Fin k) (Fin k) ℂ) i j =
    ((1 : Matrix (Fin k) (Fin k) C(X, ℂ)) i j) x
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The full trivial finite projection class of a block-summed matrix axis
is the sum of the two full trivial finite projection classes. -/
theorem trivial_matrix_toKZero_add (m n : ℕ) :
    (ProjectionFamily.trivial X (Fin (m + n))).toKZero =
      (ProjectionFamily.trivial X (Fin m)).toKZero +
        (ProjectionFamily.trivial X (Fin n)).toKZero := by
  change KZero.mk (ProjectionFamily.trivial X (Fin (m + n))).toCycle =
    KZero.mk (ProjectionFamily.trivial X (Fin m)).toCycle +
      KZero.mk (ProjectionFamily.trivial X (Fin n)).toCycle
  rw [← KZero.mk_add]
  congr 1
  apply Cycle.eq_of_proj_eq
  change (ProjectionFamily.trivial X (Fin (m + n))).toMatrixSection =
    blockSum (ProjectionFamily.trivial X (Fin m)).toMatrixSection
      (ProjectionFamily.trivial X (Fin n)).toMatrixSection
  rw [trivial_toMatrixSection_eq_one X (m + n),
    trivial_toMatrixSection_eq_one X m,
    trivial_toMatrixSection_eq_one X n]
  simp [blockSum, Matrix.fromBlocks_one]

variable [CompactSpace X]

/-- At one common clearing shift the genuinely corrected finite Laurent
Riesz K₀ class is additive under coefficientwise block sum. -/
theorem matrixLaurentCorrectedSpectralKZero_diagonal
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (r : ℕ)
    (hra : matrixLaurentShift X a ≤ r)
    (hrb : matrixLaurentShift X b ≤ r)
    (hrc : matrixLaurentShift X
      (matrixLaurentDiagonalCoefficientsOp X a b) ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hb : ∀ p : X × Circle, IsUnit (matrixLaurentEval X b p)) :
    matrixLaurentCorrectedSpectralKZero X
      (matrixLaurentDiagonalCoefficientsOp X a b) r hrc
      (matrixLaurentDiagonalCoefficientsOp_unit X a b ha hb) =
    matrixLaurentCorrectedSpectralKZero X a r hra ha +
      matrixLaurentCorrectedSpectralKZero X b r hrb hb := by
  have hfull :
      (ProjectionFamily.trivial X (Fin (Fintype.card (Fin (m + n))))).toKZero =
      (ProjectionFamily.trivial X (Fin (Fintype.card (Fin m)))).toKZero +
        (ProjectionFamily.trivial X (Fin (Fintype.card (Fin n)))).toKZero := by
    rw [Fintype.card_fin (m + n), Fintype.card_fin m,
      Fintype.card_fin n]
    exact trivial_matrix_toKZero_add X m n
  have hclass :=
    matrixLaurentPolynomialCoefficientsAtShift_diagonal_spectralKZero
      X a b r hra hrb hrc ha hb
  unfold matrixLaurentCorrectedSpectralKZero
  rw [hfull, hclass, smul_add]
  abel

/-- The support-derived corrected spectral index of a finite Laurent
matrix loop is additive under coefficientwise block sum. -/
theorem matrixLaurentSpectralIndex_diagonal
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hb : ∀ p : X × Circle, IsUnit (matrixLaurentEval X b p)) :
    matrixLaurentSpectralIndex X
      (matrixLaurentDiagonalCoefficientsOp X a b)
      (matrixLaurentDiagonalCoefficientsOp_unit X a b ha hb) =
    matrixLaurentSpectralIndex X a ha +
      matrixLaurentSpectralIndex X b hb := by
  let c := matrixLaurentDiagonalCoefficientsOp X a b
  let hc := matrixLaurentDiagonalCoefficientsOp_unit X a b ha hb
  let r := max (matrixLaurentShift X c)
    (max (matrixLaurentShift X a) (matrixLaurentShift X b))
  have hrc : matrixLaurentShift X c ≤ r := le_max_left _ _
  have hra : matrixLaurentShift X a ≤ r :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hrb : matrixLaurentShift X b ≤ r :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  change matrixLaurentSpectralIndex X c hc =
    matrixLaurentSpectralIndex X a ha + matrixLaurentSpectralIndex X b hb
  calc
    matrixLaurentSpectralIndex X c hc =
        matrixLaurentCorrectedSpectralKZero X c r hrc hc :=
      (matrixLaurentCorrectedSpectralKZero_eq_native X c r hrc hc).symm
    _ = matrixLaurentCorrectedSpectralKZero X a r hra ha +
          matrixLaurentCorrectedSpectralKZero X b r hrb hb :=
      matrixLaurentCorrectedSpectralKZero_diagonal X a b r hra hrb hrc ha hb
    _ = matrixLaurentSpectralIndex X a ha +
          matrixLaurentSpectralIndex X b hb := by
      rw [matrixLaurentCorrectedSpectralKZero_eq_native X a r hra ha,
        matrixLaurentCorrectedSpectralKZero_eq_native X b r hrb hb]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorUnitary
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.TensorColumn
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSumReindex
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Splitting the diagonalized Bott tensor into two finite blocks

The finite product index `Fin (n * 2)` is relabelled as `Fin (n + n)`, with
the Bott first coordinate preceding its orthogonal complement.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

private theorem positiveBottFirstProjection_blockSum :
    positiveBottFirstProjection =
      blockSum (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def finOneCast (n : ℕ) : Fin n ≃ Fin (n * 1) :=
  (finCongr (Nat.mul_one n)).symm

private theorem finOneCast_apply (n : ℕ) (i : Fin n) :
    finOneCast n i = finProdFinEquiv (i, (0 : Fin 1)) := by
  apply Fin.ext
  simp [finOneCast, finProdFinEquiv_apply_val]

/-- The exact finite equivalence that places the Bott first coordinate before
its orthogonal complement. -/
def positiveBottAnchorBlockEquiv (n : ℕ) :
    Fin (n + n) ≃ Fin (n * 2) :=
  (finSumCongr (finOneCast n) (finOneCast n)).trans
    (finProdSumRight n 1 1).symm

private theorem kron_fin_one (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) :
    (kron (multiplicationPairing ℂ) P
      (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
        (finOneCast n) (finOneCast n) = P := by
  ext i j
  rw [Matrix.submatrix_apply, finOneCast_apply, finOneCast_apply,
    kron_apply]
  simp [multiplicationPairing_apply]

private theorem tensorFirstProjection_rawBlock (n : ℕ)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    (tensorMatrix P positiveBottFirstProjection).submatrix
        (finProdSumRight n 1 1).symm
        (finProdSumRight n 1 1).symm =
      blockSum (kron (multiplicationPairing ℂ) P
          (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (0 : Matrix (Fin (n * 1)) (Fin (n * 1)) ℂ) := by
  have h := kron_blockSum_right (multiplicationPairing ℂ) P
    (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (0 : Matrix (Fin 1) (Fin 1) ℂ)
  rw [← positiveBottFirstProjection_blockSum,
    kron_zero_right] at h
  rw [tensorMatrix_eq_kron, ← h]
  simp [Matrix.submatrix_submatrix]

/-- The diagonalized tensor line is the first direct-sum block after the
finite factor reindexing. -/
theorem positiveBottAnchorTensor_reindex_firstProjection (n : ℕ)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    (tensorMatrix P positiveBottFirstProjection).submatrix
        (positiveBottAnchorBlockEquiv n)
        (positiveBottAnchorBlockEquiv n) =
      blockSum P (0 : Matrix (Fin n) (Fin n) ℂ) := by
  have h := congrArg
    (fun M : Matrix (Fin (n * 1 + n * 1)) (Fin (n * 1 + n * 1)) ℂ =>
      M.submatrix (finSumCongr (finOneCast n) (finOneCast n))
        (finSumCongr (finOneCast n) (finOneCast n)))
    (tensorFirstProjection_rawBlock n P)
  rw [Matrix.submatrix_submatrix] at h
  rw [blockSum_submatrix, kron_fin_one] at h
  simp only [Matrix.submatrix_zero] at h
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

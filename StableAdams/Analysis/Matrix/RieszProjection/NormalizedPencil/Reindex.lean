module

public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalized coefficients under separate row and column permutations

A finite pencil can be reindexed differently in rows and columns. The row
permutation cancels in its normalized coefficient; only the column relabeling
remains.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- Separately reindexing the rows and columns of an affine pencil relabels
its normalized coefficient by the column index alone. -/
theorem normalizedPencilCoefficient_reindex
    (er ec : α ≃ β) (a b : Matrix α α ℂ) :
    normalizedPencilCoefficient (Matrix.reindex er ec a)
      (Matrix.reindex er ec b) =
    Matrix.reindex ec ec (normalizedPencilCoefficient a b) := by
  have hsum : Matrix.reindex er ec a + Matrix.reindex er ec b =
      Matrix.reindex er ec (a + b) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.add_apply]
  unfold normalizedPencilCoefficient
  rw [hsum, Matrix.inv_reindex]
  simp only [Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv (a + b)⁻¹ a ec.symm er.symm ec.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

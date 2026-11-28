module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Affine coefficients of a diagonal block pencil

Distributing the degree axis across a direct sum carries both affine
coefficients of the literal polynomial block pencil to diagonal sums.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

/-- Distribute the degree axis across a two-block coefficient space. -/
def blockPencilCoefficientIndex (d m n : ℕ) :
    ((Fin (d + 1) × Fin m) ⊕ (Fin (d + 1) × Fin n)) ≃
      Fin (d + 1) × Fin (m + n) :=
  (Equiv.prodSumDistrib (Fin (d + 1)) (Fin m) (Fin n)).symm.trans
    ((Equiv.refl (Fin (d + 1))).prodCongr finSumFinEquiv)

@[simp]
theorem blockPencilCoefficientIndex_inl (d m n : ℕ)
    (r : Fin (d + 1)) (i : Fin m) :
    blockPencilCoefficientIndex d m n (Sum.inl (r, i)) =
      (r, Fin.castAdd n i) := by
  simp [blockPencilCoefficientIndex]

@[simp]
theorem blockPencilCoefficientIndex_inr (d m n : ℕ)
    (r : Fin (d + 1)) (i : Fin n) :
    blockPencilCoefficientIndex d m n (Sum.inr (r, i)) =
      (r, Fin.natAdd m i) := by
  simp [blockPencilCoefficientIndex]

private theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem natAdd_ne_castAdd {m n : ℕ} (i : Fin n) (j : Fin m) :
    Fin.natAdd m i ≠ Fin.castAdd n j :=
  (castAdd_ne_natAdd j i).symm

/-- The leading affine coefficient of a coefficient-wise diagonal polynomial
block pencil splits after degree-axis distribution. -/
theorem finiteMatrixBlockPencilLeading_diagonal_shuffle {d m n : ℕ} :
    (finiteMatrixBlockPencilLeading d (Fin (m + n))).submatrix
        (blockPencilCoefficientIndex d m n)
        (blockPencilCoefficientIndex d m n) =
      Matrix.fromBlocks (finiteMatrixBlockPencilLeading d (Fin m)) 0 0
        (finiteMatrixBlockPencilLeading d (Fin n)) := by
  ext i j
  rcases i with ⟨r, i⟩ | ⟨r, i⟩ <;>
    rcases j with ⟨s, j⟩ | ⟨s, j⟩ <;>
    simp [finiteMatrixBlockPencilLeading, Matrix.fromBlocks,
      castAdd_ne_natAdd, natAdd_ne_castAdd]

/-- The constant affine coefficient of a coefficient-wise diagonal
polynomial block pencil also splits after degree-axis distribution. -/
theorem finiteMatrixBlockPencilConstant_diagonal_shuffle
    {d m n : ℕ}
    (a : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (b : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) :
    (finiteMatrixBlockPencilConstant (fun j => blockSum (a j) (b j))).submatrix
        (blockPencilCoefficientIndex d m n)
        (blockPencilCoefficientIndex d m n) =
      Matrix.fromBlocks (finiteMatrixBlockPencilConstant a) 0 0
        (finiteMatrixBlockPencilConstant b) := by
  ext i j
  rcases i with ⟨r, i⟩ | ⟨r, i⟩ <;>
    rcases j with ⟨s, j⟩ | ⟨s, j⟩ <;>
    simp [finiteMatrixBlockPencilConstant, blockSum, Matrix.reindex_apply,
      Matrix.fromBlocks, castAdd_ne_natAdd, natAdd_ne_castAdd]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

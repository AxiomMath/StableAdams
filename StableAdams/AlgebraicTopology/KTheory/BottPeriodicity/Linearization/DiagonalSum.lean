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
# Diagonal sums of finite polynomial block pencils

A block pencil for a diagonal sum of two equal-grade matrix polynomials
becomes a block diagonal matrix after distributing its degree index
across the two coefficient-space blocks. This is a finite matrix identity,
prior to spectral-index additivity.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

/-- Distribute the degree index over a direct sum of finite coefficient axes. -/
def blockPencilSumIndex (d m n : ℕ) :
    ((Fin (d + 1) × Fin m) ⊕ (Fin (d + 1) × Fin n)) ≃
      Fin (d + 1) × Fin (m + n) :=
  (Equiv.prodSumDistrib (Fin (d + 1)) (Fin m) (Fin n)).symm.trans
    ((Equiv.refl (Fin (d + 1))).prodCongr finSumFinEquiv)

@[simp]
theorem blockPencilSumIndex_inl (d m n : ℕ)
    (r : Fin (d + 1)) (i : Fin m) :
    blockPencilSumIndex d m n (Sum.inl (r, i)) =
      (r, Fin.castAdd n i) := by
  simp [blockPencilSumIndex]

@[simp]
theorem blockPencilSumIndex_inr (d m n : ℕ)
    (r : Fin (d + 1)) (i : Fin n) :
    blockPencilSumIndex d m n (Sum.inr (r, i)) =
      (r, Fin.natAdd m i) := by
  simp [blockPencilSumIndex]

private theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem natAdd_ne_castAdd {m n : ℕ} (i : Fin n) (j : Fin m) :
    Fin.natAdd m i ≠ Fin.castAdd n j :=
  (castAdd_ne_natAdd j i).symm

/-- The literal polynomial block pencil preserves diagonal sums after
permuting its degree and coefficient axes. -/
theorem finiteMatrixBlockPencil_diagonal_shuffle
    {d m n : ℕ}
    (a : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (b : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (finiteMatrixBlockPencil (fun j => blockSum (a j) (b j)) z).submatrix
        (blockPencilSumIndex d m n) (blockPencilSumIndex d m n) =
      Matrix.fromBlocks (finiteMatrixBlockPencil a z) 0 0
        (finiteMatrixBlockPencil b z) := by
  ext i j
  rcases i with ⟨r, i⟩ | ⟨r, i⟩ <;>
    rcases j with ⟨s, j⟩ | ⟨s, j⟩ <;>
    simp [finiteMatrixBlockPencil, blockSum, Matrix.reindex_apply,
      Matrix.fromBlocks, Matrix.submatrix_apply, castAdd_ne_natAdd,
      natAdd_ne_castAdd]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

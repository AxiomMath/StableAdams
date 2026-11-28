module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadShift
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block decomposition of a padded finite matrix pencil

The extra row and column caused by a literal zero top coefficient form a
lower triangular block extension of the old block pencil. The lower-left
block has only a term linear in the spectral variable.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- Split the last block off the enlarged product index. -/
def paddedBlockIndexEquiv (d : ℕ) (ι : Type*) :
    ((Fin (d + 1) × ι) ⊕ ι) ≃ (Fin (d + 2) × ι) :=
  ((Equiv.refl (Fin (d + 1) × ι)).sumCongr
      (Equiv.uniqueProd ι (Fin 1)).symm).trans
    ((Equiv.sumProdDistrib (Fin (d + 1)) (Fin 1) ι).symm.trans
      ((finSumFinEquiv : Fin (d + 1) ⊕ Fin 1 ≃ Fin (d + 2)).prodCongr
        (Equiv.refl ι)))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem paddedBlockIndexEquiv_inl (j : Fin (d + 1)) (u : ι) :
    paddedBlockIndexEquiv d ι (Sum.inl (j, u)) = (j.castSucc, u) := by
  simp [paddedBlockIndexEquiv]
  apply Fin.ext
  rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem paddedBlockIndexEquiv_inr (u : ι) :
    paddedBlockIndexEquiv d ι (Sum.inr u) = (Fin.last (d + 1), u) := by
  simp [paddedBlockIndexEquiv, Equiv.uniqueProd_symm_apply]
  apply Fin.ext
  simp

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem paddedBlockIndexEquiv_symm_castSucc
    (j : Fin (d + 1)) (u : ι) :
    (paddedBlockIndexEquiv d ι).symm (j.castSucc, u) = Sum.inl (j, u) := by
  simpa only [paddedBlockIndexEquiv_inl] using
    (paddedBlockIndexEquiv d ι).symm_apply_apply (Sum.inl (j, u))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem paddedBlockIndexEquiv_symm_last (u : ι) :
    (paddedBlockIndexEquiv d ι).symm (Fin.last (d + 1), u) = Sum.inr u := by
  simpa only [paddedBlockIndexEquiv_inr] using
    (paddedBlockIndexEquiv d ι).symm_apply_apply (Sum.inr u)

/-- The new last row meets only the formerly last block, with coefficient
`-z` there. -/
def paddedBlockLower (z : ℂ) : Matrix ι (Fin (d + 1) × ι) ℂ :=
  fun u c => if c.1 = Fin.last d then if u = c.2 then -z else 0 else 0

omit [Fintype ι] in
/-- After splitting the new last block, the padded pencil is literally
lower block triangular with identity in the added diagonal block. -/
theorem finiteMatrixBlockPencil_pad_decomposition
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencil (finiteMatrixPolynomialPad a) z =
      Matrix.reindex (paddedBlockIndexEquiv d ι)
        (paddedBlockIndexEquiv d ι)
        (Matrix.fromBlocks (finiteMatrixBlockPencil a z) 0
          (paddedBlockLower (d := d) z) 1) := by
  ext r c
  obtain ⟨r', rfl⟩ := (paddedBlockIndexEquiv d ι).surjective r
  obtain ⟨c', rfl⟩ := (paddedBlockIndexEquiv d ι).surjective c
  rcases r' with ⟨j,u⟩ | u
  · rcases c' with ⟨k,v⟩ | v
    · simp [finiteMatrixBlockPencil, finiteMatrixPolynomialPad,
        Matrix.reindex_apply, Matrix.fromBlocks]
      simp only [Fin.ext_iff, Fin.val_castSucc]
      rfl
    · simp [finiteMatrixBlockPencil, finiteMatrixPolynomialPad,
        Matrix.reindex_apply, Matrix.fromBlocks]
      intro hj hp huv
      have hv := congrArg Fin.val hp
      change j.val - 1 = d + 1 at hv
      omega
  · rcases c' with ⟨k,v⟩ | v
    · simp [finiteMatrixBlockPencil, paddedBlockLower,
        Matrix.reindex_apply, Matrix.fromBlocks]
      simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      have hne : d + 1 ≠ k.val := by omega
      simp only [ite_eq_right hne]
      change (if d = k.val then (if u = v then -z else 0) else 0) =
        if k.val = d then (if u = v then -z else 0) else 0
      simp [eq_comm]
    · simp [finiteMatrixBlockPencil,
        Matrix.reindex_apply, Matrix.fromBlocks, Matrix.one_apply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

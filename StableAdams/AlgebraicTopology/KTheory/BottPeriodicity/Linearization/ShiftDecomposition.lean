module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadShift
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block decomposition of a shifted finite matrix pencil

For multiplication of a matrix polynomial by the spectral variable, move the
first recurrence row to the front and put the new degree-zero column first.
The resulting affine pencil is upper triangular, with `-z` on the new
one-block diagonal and the old pencil on the other diagonal.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- The new first column followed by all the old polynomial columns. -/
def shiftedBlockColumnEquiv (d : ℕ) (ι : Type*) :
    (ι ⊕ (Fin (d + 1) × ι)) ≃ (Fin (d + 2) × ι) where
  toFun
    | Sum.inl u => (0, u)
    | Sum.inr (j, u) => (j.succ, u)
  invFun r := Fin.cases (Sum.inl r.2)
    (fun j => Sum.inr (j, r.2)) r.1
  left_inv := by
    intro x
    rcases x with u | ⟨j, u⟩ <;> rfl
  right_inv := by
    rintro ⟨j, u⟩
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- The new recurrence row comes first; the old top row then precedes the
remaining old recurrence rows. -/
def shiftedBlockRowEquiv (d : ℕ) (ι : Type*) :
    (ι ⊕ (Fin (d + 1) × ι)) ≃ (Fin (d + 2) × ι) :=
  (shiftedBlockColumnEquiv d ι).trans
    ((Equiv.swap (0 : Fin (d + 2)) 1).prodCongr (Equiv.refl ι))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockColumnEquiv_inl (u : ι) :
    shiftedBlockColumnEquiv d ι (Sum.inl u) = (0, u) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockColumnEquiv_inr (j : Fin (d + 1)) (u : ι) :
    shiftedBlockColumnEquiv d ι (Sum.inr (j, u)) = (j.succ, u) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockRowEquiv_inl (u : ι) :
    shiftedBlockRowEquiv d ι (Sum.inl u) = (1, u) := by
  simp [shiftedBlockRowEquiv]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockRowEquiv_inr_zero (u : ι) :
    shiftedBlockRowEquiv d ι (Sum.inr (0, u)) = (0, u) := by
  simp [shiftedBlockRowEquiv]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockRowEquiv_inr_succ (j : Fin d) (u : ι) :
    shiftedBlockRowEquiv d ι (Sum.inr (j.succ, u)) = (j.succ.succ, u) := by
  simp [shiftedBlockRowEquiv,
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (Fin.succ_succ_ne_one j)]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockColumnEquiv_symm_zero (u : ι) :
    (shiftedBlockColumnEquiv d ι).symm (0, u) = Sum.inl u := by
  simpa only [shiftedBlockColumnEquiv_inl] using
    (shiftedBlockColumnEquiv d ι).symm_apply_apply (Sum.inl u)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockColumnEquiv_symm_succ
    (j : Fin (d + 1)) (u : ι) :
    (shiftedBlockColumnEquiv d ι).symm (j.succ, u) = Sum.inr (j, u) := by
  simpa only [shiftedBlockColumnEquiv_inr] using
    (shiftedBlockColumnEquiv d ι).symm_apply_apply (Sum.inr (j, u))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockRowEquiv_symm_one (u : ι) :
    (shiftedBlockRowEquiv d ι).symm (1, u) = Sum.inl u := by
  simpa only [shiftedBlockRowEquiv_inl] using
    (shiftedBlockRowEquiv d ι).symm_apply_apply (Sum.inl u)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockRowEquiv_symm_zero (u : ι) :
    (shiftedBlockRowEquiv d ι).symm (0, u) = Sum.inr (0, u) := by
  simpa only [shiftedBlockRowEquiv_inr_zero] using
    (shiftedBlockRowEquiv d ι).symm_apply_apply (Sum.inr (0, u))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem shiftedBlockRowEquiv_symm_succ_succ
    (j : Fin d) (u : ι) :
    (shiftedBlockRowEquiv d ι).symm (j.succ.succ, u) =
      Sum.inr (j.succ, u) := by
  simpa only [shiftedBlockRowEquiv_inr_succ] using
    (shiftedBlockRowEquiv d ι).symm_apply_apply (Sum.inr (j.succ, u))

/-- The off-diagonal row has identity at the formerly first column. -/
def shiftedBlockUpper : Matrix ι (Fin (d + 1) × ι) ℂ :=
  fun u c => if c.1 = 0 then if u = c.2 then 1 else 0 else 0

omit [Fintype ι] in
/-- Reindexing the literal shifted pencil gives the upper triangular
row-swapped affine pencil. -/
theorem finiteMatrixBlockPencil_shift_decomposition
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencil (finiteMatrixPolynomialShift a) z =
      Matrix.reindex (shiftedBlockRowEquiv d ι)
        (shiftedBlockColumnEquiv d ι)
        (Matrix.fromBlocks ((-z) • (1 : Matrix ι ι ℂ))
          (shiftedBlockUpper (d := d)) 0 (finiteMatrixBlockPencil a z)) := by
  ext r c
  obtain ⟨r', rfl⟩ := (shiftedBlockRowEquiv d ι).surjective r
  obtain ⟨c', rfl⟩ := (shiftedBlockColumnEquiv d ι).surjective c
  rcases r' with u | ⟨j,u⟩
  · rcases c' with v | ⟨k,v⟩
    · simp [finiteMatrixBlockPencil, Matrix.reindex_apply,
        Matrix.fromBlocks, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      change (if (0 : Fin (d + 2)) = 0 then
          (if u = v then -z else 0) else 0) =
        -(if u = v then z else 0)
      by_cases h : u = v <;> simp [h]
    · simp [finiteMatrixBlockPencil, shiftedBlockUpper,
        Matrix.reindex_apply, Matrix.fromBlocks]
      change (if (1 : Fin (d + 2)) = k.succ then
          (if u = v then 1 else 0) else
          if (0 : Fin (d + 2)) = k.succ then
            (if u = v then -z else 0) else 0) =
        if k = 0 then (if u = v then 1 else 0) else 0
      have h0 : (0 : Fin (d + 2)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      have h1 : ((1 : Fin (d + 2)) = k.succ) ↔ k = 0 := by
        constructor
        · intro hk
          change (0 : Fin (d + 1)).succ = k.succ at hk
          exact (Fin.succ_injective (d + 1) hk).symm
        · intro hk
          subst k
          rfl
      simp only [h0, h1, ↓reduceIte]
  · cases j using Fin.cases with
    | zero =>
      rcases c' with v | ⟨k,v⟩
      · simp [finiteMatrixBlockPencil, finiteMatrixPolynomialShift,
          Matrix.reindex_apply, Matrix.fromBlocks]
      · simp [finiteMatrixBlockPencil, finiteMatrixPolynomialShift,
          Matrix.reindex_apply, Matrix.fromBlocks]
    | succ j =>
      rcases c' with v | ⟨k,v⟩
      · simp [finiteMatrixBlockPencil, Matrix.reindex_apply,
          Matrix.fromBlocks]
        intro hp _
        have hv := congrArg Fin.val hp
        change j.val + 1 = 0 at hv
        omega
      · simp [finiteMatrixBlockPencil, Matrix.reindex_apply,
          Matrix.fromBlocks]
        simp only [Fin.ext_iff, Fin.val_succ]
        change (if j.val + 1 = k.val then (if u = v then 1 else 0) else
          if j.val + 1 = k.val + 1 then (if u = v then -z else 0) else 0) =
          if j.val + 1 = k.val then (if u = v then 1 else 0) else
          if j.val = k.val then (if u = v then -z else 0) else 0
        have heq : (j.val + 1 = k.val + 1) ↔ j.val = k.val := by omega
        simp only [heq]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

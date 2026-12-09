module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.Stabilization
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Literal identity-block form of the stabilized polynomial

The zero endpoint of the stable pencil homotopy has the polynomial in its
leading block and identity on every recurrence block. An explicit finite
index equivalence exposes these blocks.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open Matrix

variable {ι : Type*} [DecidableEq ι]
variable {d : ℕ}

/-- Separate the leading coefficient block from the `d` remaining blocks. -/
def stabilizedBlockEquiv (d : ℕ) (ι : Type*) :
    (ι ⊕ (Fin d × ι)) ≃ (Fin (d + 1) × ι) where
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

omit [DecidableEq ι] in
@[simp] theorem stabilizedBlockEquiv_inl (u : ι) :
    stabilizedBlockEquiv d ι (Sum.inl u) = (0, u) := rfl

omit [DecidableEq ι] in
@[simp] theorem stabilizedBlockEquiv_inr (j : Fin d) (u : ι) :
    stabilizedBlockEquiv d ι (Sum.inr (j, u)) = (j.succ, u) := rfl

omit [DecidableEq ι] in
@[simp] theorem stabilizedBlockEquiv_symm_zero (u : ι) :
    (stabilizedBlockEquiv d ι).symm (0, u) = Sum.inl u := by
  simpa only [stabilizedBlockEquiv_inl] using
    (stabilizedBlockEquiv d ι).symm_apply_apply (Sum.inl u)

omit [DecidableEq ι] in
@[simp] theorem stabilizedBlockEquiv_symm_succ (j : Fin d) (u : ι) :
    (stabilizedBlockEquiv d ι).symm (j.succ, u) = Sum.inr (j, u) := by
  simpa only [stabilizedBlockEquiv_inr] using
    (stabilizedBlockEquiv d ι).symm_apply_apply (Sum.inr (j, u))

/-- The zero endpoint is literally a polynomial block and an identity block,
before the final `Fin` coordinate renaming. -/
theorem finiteMatrixPolynomialStabilized_fromBlocks
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixPolynomialStabilized a z =
      Matrix.reindex (stabilizedBlockEquiv d ι) (stabilizedBlockEquiv d ι)
        (Matrix.fromBlocks (finiteMatrixPolynomialEval a z) 0 0
          (1 : Matrix (Fin d × ι) (Fin d × ι) ℂ)) := by
  ext r c
  obtain ⟨r', rfl⟩ := (stabilizedBlockEquiv d ι).surjective r
  obtain ⟨c', rfl⟩ := (stabilizedBlockEquiv d ι).surjective c
  rcases r' with u | ⟨j, u⟩
  · rcases c' with v | ⟨k, v⟩
    · simp [finiteMatrixPolynomialStabilized, finiteMatrixBlockPencil,
        Matrix.reindex_apply, Matrix.fromBlocks]
    · simp [finiteMatrixPolynomialStabilized, finiteMatrixBlockPencil,
        Matrix.reindex_apply, Matrix.fromBlocks]
  · rcases c' with v | ⟨k, v⟩
    · simp [finiteMatrixPolynomialStabilized, finiteMatrixBlockPencil,
        Matrix.reindex_apply, Matrix.fromBlocks]
    · simp [finiteMatrixPolynomialStabilized, finiteMatrixBlockPencil,
        Matrix.reindex_apply, Matrix.fromBlocks, Matrix.one_apply,
        Prod.mk.injEq]
      by_cases hj : j = k <;> by_cases huv : u = v <;> simp [hj, huv]


variable [Fintype ι]

/-- Canonical coordinates on the leading polynomial block. -/
def stabilizedFinHeadEquiv (ι : Type*) [Fintype ι] :
    ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι

/-- Canonical coordinates on the remaining recurrence blocks. -/
def stabilizedFinTailEquiv (d : ℕ) (ι : Type*) [Fintype ι] :
    (Fin d × ι) ≃ Fin (d * Fintype.card ι) :=
  ((Equiv.refl (Fin d)).prodCongr (stabilizedFinHeadEquiv ι)).trans
    finProdFinEquiv

/-- A finite renaming with the leading block before all recurrence blocks. -/
def stabilizedFinBlockEquiv (d : ℕ) (ι : Type*) [Fintype ι] :
    (Fin (d + 1) × ι) ≃ Fin (Fintype.card ι + d * Fintype.card ι) :=
  (stabilizedBlockEquiv d ι).symm.trans
    ((Equiv.sumCongr (stabilizedFinHeadEquiv ι)
      (stabilizedFinTailEquiv d ι)).trans finSumFinEquiv)

private theorem stabilized_fromBlocks_fin_reindex
    (A : Matrix ι ι ℂ) :
    Matrix.reindex
        (Equiv.sumCongr (stabilizedFinHeadEquiv ι)
          (stabilizedFinTailEquiv d ι))
        (Equiv.sumCongr (stabilizedFinHeadEquiv ι)
          (stabilizedFinTailEquiv d ι))
        (Matrix.fromBlocks A 0 0
          (1 : Matrix (Fin d × ι) (Fin d × ι) ℂ)) =
      Matrix.fromBlocks
        (Matrix.reindex (stabilizedFinHeadEquiv ι)
          (stabilizedFinHeadEquiv ι) A) 0 0
        (1 : Matrix (Fin (d * Fintype.card ι))
          (Fin (d * Fintype.card ι)) ℂ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.reindex_apply, Matrix.fromBlocks]
  exact congrFun (congrFun (Matrix.submatrix_one_equiv
    (stabilizedFinTailEquiv d ι).symm) i) j

/-- Under aligned finite coordinates, the entire zero endpoint is literally
`F(z) ⊞ 1`, with no condition on the polynomial coefficients. -/
theorem finiteMatrixPolynomialStabilized_finBlockSum
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    Matrix.reindex (stabilizedFinBlockEquiv d ι)
        (stabilizedFinBlockEquiv d ι)
        (finiteMatrixPolynomialStabilized a z) =
      blockSum
        (Matrix.reindex (stabilizedFinHeadEquiv ι)
          (stabilizedFinHeadEquiv ι) (finiteMatrixPolynomialEval a z))
        (1 : Matrix (Fin (d * Fintype.card ι))
          (Fin (d * Fintype.card ι)) ℂ) := by
  rw [finiteMatrixPolynomialStabilized_fromBlocks]
  calc
    Matrix.reindex (stabilizedFinBlockEquiv d ι)
        (stabilizedFinBlockEquiv d ι)
        (Matrix.reindex (stabilizedBlockEquiv d ι)
          (stabilizedBlockEquiv d ι)
          (Matrix.fromBlocks (finiteMatrixPolynomialEval a z) 0 0 1)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.reindex
          (Equiv.sumCongr (stabilizedFinHeadEquiv ι)
            (stabilizedFinTailEquiv d ι))
          (Equiv.sumCongr (stabilizedFinHeadEquiv ι)
            (stabilizedFinTailEquiv d ι))
          (Matrix.fromBlocks (finiteMatrixPolynomialEval a z) 0 0 1)) := by
            ext i j
            simp [Matrix.reindex_apply, stabilizedFinBlockEquiv]
    _ = _ := by
      rw [stabilized_fromBlocks_fin_reindex]
      rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

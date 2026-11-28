module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.Linearization
public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal degree-one block pencil of an elementary projection loop

After reindexing the two polynomial grades as a sum of copies of the matrix
index, the leading and constant coefficients of the literal finite block
pencil have the explicit two-by-two block forms used in the algebraic
normalization calculation.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rename the two polynomial grades as the two summands of `ι ⊕ ι`. -/
def elementaryTwoBlockEquiv : (ι ⊕ ι) ≃ Fin 2 × ι where
  toFun := fun s => Sum.elim (fun i => (0, i)) (fun i => (1, i)) s
  invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by
    intro s
    cases s <;> simp
  right_inv := by
    intro p
    rcases p with ⟨k, i⟩
    fin_cases k <;> simp

/-- The constant and linear coefficients of `P + z(1-P)`. -/
def elementaryProjectionPolynomial (P : Matrix ι ι ℂ) :
    Fin 2 → Matrix ι ι ℂ :=
  fun j => if j = 0 then P else 1 - P

/-- The reindexed leading block coefficient is the advertised explicit
matrix with `-1` in its lower-left block. -/
theorem elementaryProjectionBlockLeading_reindex :
    Matrix.reindex (elementaryTwoBlockEquiv (ι := ι)).symm
      (elementaryTwoBlockEquiv (ι := ι)).symm
      (finiteMatrixBlockPencilLeading 1 ι) =
    elementaryProjectionBlockLeading ι := by
  ext i j
  cases i <;> cases j <;>
    simp [elementaryTwoBlockEquiv, elementaryProjectionBlockLeading,
      finiteMatrixBlockPencilLeading, Matrix.reindex_apply]
  case inr.inl =>
    dsimp [Matrix.neg_apply, Matrix.one_apply]
    split_ifs with hpred
    · simp [hpred, neg_ite]
      rfl
    · exact False.elim (hpred (by rfl))

omit [Fintype ι] in
/-- The reindexed constant coefficient records the actual two polynomial
coefficients in its upper row and the identity in its lower-right block. -/
theorem elementaryProjectionBlockConstant_reindex
    (P : Matrix ι ι ℂ) :
    Matrix.reindex (elementaryTwoBlockEquiv (ι := ι)).symm
      (elementaryTwoBlockEquiv (ι := ι)).symm
      (finiteMatrixBlockPencilConstant (elementaryProjectionPolynomial P)) =
    Matrix.fromBlocks P (1 - P) 0 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [elementaryTwoBlockEquiv, elementaryProjectionPolynomial,
      finiteMatrixBlockPencilConstant, Matrix.reindex_apply,
      Matrix.one_apply]
  all_goals rfl

/-- For an idempotent `P`, the reindexed actual normalized degree-one block
pencil is the explicit lower triangular coefficient from the algebraic
calculation. -/
theorem elementaryProjectionBlockNormalized_reindex
    (P : Matrix ι ι ℂ) (hP : P * P = P) :
    Matrix.reindex (elementaryTwoBlockEquiv (ι := ι)).symm
      (elementaryTwoBlockEquiv (ι := ι)).symm
      (normalizedPencilCoefficient
        (finiteMatrixBlockPencilLeading 1 ι)
        (finiteMatrixBlockPencilConstant (elementaryProjectionPolynomial P))) =
    elementaryProjectionBlockNormalized P := by
  rw [← normalizedPencilCoefficient_reindex
    (elementaryTwoBlockEquiv (ι := ι)).symm (elementaryTwoBlockEquiv (ι := ι)).symm]
  rw [elementaryProjectionBlockLeading_reindex,
    elementaryProjectionBlockConstant_reindex]
  change (elementaryProjectionBlockLeading ι +
    Matrix.fromBlocks P (1 - P) 0 1)⁻¹ *
    elementaryProjectionBlockLeading ι = _
  have hsum : elementaryProjectionBlockLeading ι +
      Matrix.fromBlocks P (1 - P) 0 1 = elementaryProjectionBlockAtOne P := by
    ext i j
    cases i <;> cases j <;>
      simp [elementaryProjectionBlockLeading, elementaryProjectionBlockAtOne]
  rw [hsum]
  exact elementaryProjectionBlock_normalized_coefficient P hP

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

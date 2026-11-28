module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.GLAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The label tensor of the realized `(D, GL)` data is a block sum

* **`glPtMulEquiv_tGAn`**: the analytic label tensor of the `(D, GL)` data is the block sum of matrices on complex
  points (`glBlock_points`, `blockMat_map`);
* `blockMat_transpose`, **`glTI_blockGL`**: transpose-inverse commutes with block sums.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-- **The analytic label tensor of `(D, GL)` is the block sum on complex points** (positive ranks). -/
theorem glPtMulEquiv_tGAn (m k : ℕ) (a : PDGL.GP (m + 1)) (b : PDGL.GP (k + 1)) :
    glPtMulEquiv (m + 1 + (k + 1)) (tGAn a b) = blockGL (glPtMulEquiv (m + 1) a, glPtMulEquiv (k + 1) b) := by
  apply Units.ext
  show ((glEquiv _ (ptHomEquiv _ ((ptE _).symm (lift (ptE _ a) (ptE _ b) ≫ PDGL.tG (m + 1) (k + 1))))).1).map _ = _
  rw [Equiv.apply_symm_apply]
  erw [glBlock_points]
  exact blockMat_map _ _ _

lemma blockMat_transpose {i j : ℕ} (M : Matrix (Fin i) (Fin i) ℂ) (N : Matrix (Fin j) (Fin j) ℂ) :
    (blockMat M N).transpose = blockMat M.transpose N.transpose := by
  unfold blockMat
  rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero]

/-- **Transpose-inverse commutes with block sums.** -/
theorem glTI_blockGL (i j : ℕ) (A : GL (Fin i) ℂ) (B : GL (Fin j) ℂ) :
    glTI (i + j) (blockGL (A, B)) = blockGL (glTI i A, glTI j B) := by
  apply Units.ext
  show (((blockGL (A, B))⁻¹ : GL (Fin (i + j)) ℂ) : Matrix (Fin (i + j)) (Fin (i + j)) ℂ).transpose =
    blockMat (((A⁻¹ : GL (Fin i) ℂ) : Matrix (Fin i) (Fin i) ℂ).transpose)
      (((B⁻¹ : GL (Fin j) ℂ) : Matrix (Fin j) (Fin j) ℂ).transpose)
  rw [← blockMat_transpose]
  rfl

end StableAdams.ArithmeticFractureSquare.Coherent

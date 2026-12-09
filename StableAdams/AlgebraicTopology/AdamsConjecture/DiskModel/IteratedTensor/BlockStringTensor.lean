module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual iterated `𝒟` tensor of a block string: labels and equivariance

The GL-side leg `a : Z → 𝒟` sends a block string to the actual iterated realized tensor of its blocks. This file
proves its algebra on strings of positive-dimensional blocks (dims `e b + 1`):

* `tGN`: the iterated analytic label tensor of `(𝒟, GL)`;
* **`tensN_act`**: the actual iterated tensor intertwines blockwise actions with the iterated label tensor
  (`BlockPres.tXR_act`);
* `vecMul_blockMat`, **`concatN_vecMul`**: on complex points the iterated label tensor acts blockwise on concatenated
  row vectors (`glPtMulEquiv_tGAn`);
* `aStr`: the actual iterated tensor of the blocks `xrMC⁻¹ (x b)` of a block string;
* **`aStr_act`**: blockwise linear cone maps on the string give the realized action of the iterated
  label tensor.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval
  Matrix

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-- The iterated analytic label tensor. -/
def tGN : (n : ℕ) → (e : Fin (n + 1) → ℕ) → (∀ b, PDGL.GP (e b + 1)) → PDGL.GP (gradeN n e + 1)
  | 0, _, g => g 0
  | n + 1, e, g => (tGAn (g 0) (tGN n (Fin.tail e) fun b : Fin (n + 1) => (g b.succ : PDGL.GP (Fin.tail e b + 1))) :
      PDGL.GP (e 0 + 1 + (gradeN n (Fin.tail e) + 1)))

/-- **The actual iterated tensor intertwines blockwise actions with the iterated label tensor.** -/
theorem tensN_act : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (X : ∀ b, dglBlock.Xr (e b + 1)) (g : ∀ b, PDGL.GP (e b + 1)),
    tensN n e (fun b => dglBlock.actR (e b + 1) (X b) (g b)) =
      dglBlock.actR (gradeN n e + 1) (tensN n e X) (tGN n e g)
  | 0, _, _, _ => rfl
  | n + 1, e, X, g => by
    show dglBlock.tXR (e 0 + 1) (gradeN n (Fin.tail e) + 1) (dglBlock.actR (e 0 + 1) (X 0) (g 0))
        (tensN n (Fin.tail e) fun b : Fin (n + 1) =>
          dglBlock.actR (Fin.tail e b + 1) (X b.succ : dglBlock.Xr (Fin.tail e b + 1)) (g b.succ)) = _
    have ih := tensN_act n (Fin.tail e) (fun b : Fin (n + 1) => (X b.succ : dglBlock.Xr (Fin.tail e b + 1)))
      (fun b : Fin (n + 1) => (g b.succ : PDGL.GP (Fin.tail e b + 1)))
    erw [ih]
    exact BlockPres.tXR_act (B := dglBlock) _ _ _ _ _ _

theorem vecMul_blockMat {i j : ℕ} (u : Fin i → ℂ) (v : Fin j → ℂ) (M : Matrix (Fin i) (Fin i) ℂ)
    (N : Matrix (Fin j) (Fin j) ℂ) :
    vecMul (Fin.append u v) (StableAdams.AlgebraicPermutativeCategories.blockMat M N) = Fin.append (vecMul u M) (vecMul v N) := by
  unfold StableAdams.AlgebraicPermutativeCategories.blockMat
  rw [Matrix.submatrix_vecMul_equiv, Equiv.symm_symm]
  have h1 : Fin.append u v ∘ finSumFinEquiv = Sum.elim u v := by
    funext p
    rcases p with p | p
    · simp
    · simp
  rw [h1, Matrix.vecMul_fromBlocks, Matrix.vecMul_zero, Matrix.vecMul_zero, add_zero, zero_add]
  funext k
  refine Fin.addCases (motive := fun k => (Sum.elim (vecMul u M) (vecMul v N) ∘ finSumFinEquiv.symm) k =
    Fin.append (vecMul u M) (vecMul v N) k) (fun p => ?_) (fun p => ?_) k
  · simp
  · simp

/-- **The iterated label tensor acts blockwise on concatenated row vectors.** -/
theorem concatN_vecMul : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (w : ∀ b, Fin (e b + 1) → ℂ) (g : ∀ b, PDGL.GP (e b + 1)),
    vecMul (concatN n e w) ((glPtMulEquiv (gradeN n e + 1) (tGN n e g) : GL (Fin (gradeN n e + 1)) ℂ) :
      Matrix (Fin (gradeN n e + 1)) (Fin (gradeN n e + 1)) ℂ) =
      concatN n e fun b => vecMul (w b) ((glPtMulEquiv (e b + 1) (g b) : GL (Fin (e b + 1)) ℂ) :
        Matrix (Fin (e b + 1)) (Fin (e b + 1)) ℂ)
  | 0, _, _, _ => rfl
  | n + 1, e, w, g => by
    show vecMul (Fin.append (w 0) (concatN n (Fin.tail e) fun b : Fin (n + 1) =>
        (w b.succ : Fin (Fin.tail e b + 1) → ℂ)))
      ((glPtMulEquiv (e 0 + 1 + (gradeN n (Fin.tail e) + 1)) (tGAn (g 0) (tGN n (Fin.tail e)
        fun b : Fin (n + 1) => (g b.succ : PDGL.GP (Fin.tail e b + 1)))) :
          GL (Fin (e 0 + 1 + (gradeN n (Fin.tail e) + 1))) ℂ) :
        Matrix (Fin (e 0 + 1 + (gradeN n (Fin.tail e) + 1))) (Fin (e 0 + 1 + (gradeN n (Fin.tail e) + 1))) ℂ) = _
    rw [glPtMulEquiv_tGAn]
    show vecMul _ (StableAdams.AlgebraicPermutativeCategories.blockMat _ _) = _
    rw [vecMul_blockMat]
    have ih := concatN_vecMul n (Fin.tail e) (fun b : Fin (n + 1) => (w b.succ : Fin (Fin.tail e b + 1) → ℂ))
      (fun b : Fin (n + 1) => (g b.succ : PDGL.GP (Fin.tail e b + 1)))
    exact congrArg (Fin.append _) ih

/-- **The actual iterated tensor of a block string.** -/
def aStr (n : ℕ) (e : Fin (n + 1) → ℕ) (x : BStr fun b => e b + 1) : dglBlock.Xr (gradeN n e + 1) :=
  tensN n e fun b => (xrMC (e b)).symm (x b)

/-- **Blockwise linear cone maps give the realized action of the iterated label tensor.** -/
theorem aStr_act (n : ℕ) (e : Fin (n + 1) → ℕ) (x : BStr fun b => e b + 1) (M : ∀ b, GL (Fin (e b + 1)) ℂ) :
    aStr n e (fun b => mcLin (M b) (x b)) =
      dglBlock.actR (gradeN n e + 1) (aStr n e x) (tGN n e fun b => (glPtMulEquiv (e b + 1)).symm (M b)) := by
  unfold aStr
  refine Eq.trans (congrArg (tensN n e) (funext fun b => ?_)) (tensN_act n e _ _)
  rw [Homeomorph.symm_apply_eq]
  erw [xrMC_actR, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]

end StableAdams.ArithmeticFractureSquare.Coherent

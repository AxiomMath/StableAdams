module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.FramedComparison.ObjectSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The flattening `∏_b ℂ^{d b} ≃ₜ ℂ^Λ`

* `flatH`: `∏_b ℂ^{d b} ≃ₜ ℂ^Λ` (`Λ = Σ_b Fin (d b)`);
* `flatH_rowLin`: for `h` in the block-diagonal subgroup `blockH d`, the flattening carries the
  blockwise row action of the diagonal blocks `projHom d h` to multiplication by the transpose of
  `h`.
-/

open Topology MulOpposite Matrix unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n : ℕ} (d : Fin n → ℕ)

/-- `∏_b ℂ^{d b} ≃ₜ ℂ^Λ`. -/
def flatH : BVec d ≃ₜ (Lam d → ℂ) where
  toFun w p := w p.1 p.2
  invFun v b i := v ⟨b, i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun b => continuous_pi fun i => continuous_apply (⟨b, i⟩ : Lam d)

variable (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n)) (hmem : ∀ l i, l ∈ C l i)
  (hmono : ∀ l (i : Fin (m l)), C l i.castSucc ⊆ C l i.succ) (hzero : ∀ l, C l 0 = {l}) (t : TreePar m)

lemma flatH_rowLin (h : blockH d) (w : BVec d) :
    flatH d (fun b => rowLin (projHom d h b) (w b)) =
      ((((h : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ))ᵀ *ᵥ flatH d w) := by
  funext p
  rw [Matrix.mulVec_transpose]
  show Matrix.vecMul (w p.1) (blockMat d ((h : GL (Lam d) ℂ) : Matrix (Lam d) (Lam d) ℂ) p.1) p.2 = _
  simp only [Matrix.vecMul, dotProduct, blockMat]
  rw [Fintype.sum_sigma, Finset.sum_eq_single p.1]
  · rfl
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [h.2.1 ⟨c, k⟩ p hc, mul_zero]
  · intro hb; exact absurd (Finset.mem_univ _) hb

end StableAdams.ArithmeticFractureSquare.Coherent

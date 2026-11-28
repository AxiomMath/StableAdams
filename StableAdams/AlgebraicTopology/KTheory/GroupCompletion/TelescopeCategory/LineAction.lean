module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.HomologyComparison
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The line on the telescope subcategory and line-equivariance of the comparison

The positive line `(1, 0)` (unlike `(0, 1)`) restricts to `𝒯`: tensoring with `(1, 0)` does not change `β`.

* **`trF10_mem`**, **`lineTF : 𝒯 → 𝒯`**: the line on `𝒯`, lying over `trF (1, 0)` on `S⁻¹𝒰`;
* **`stageT_line`**: `trU 1 ⋙ stageT (k+1) = stageT (k+1) ⋙ lineTF` strictly;
* **`tLineH`**: the line action on `H_q(B_sing 𝒯)`; **`tLeg_line`**: the positive stage legs
  intertwine it with the line on `H_q(B_sing 𝒰)`;
* **`tDesc_line`**: the comparison `H_q(Sing T) → H_q(B_sing 𝒯)` intertwines the Tel line `lineTelH` with `tLineH`,
  in every degree. Hence **`tDesc_line_pow`**.
-/

noncomputable section

open CategoryTheory Limits Polynomial Module StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

theorem idV_zero_apply (k l : ℕ) : idV 0 k l = 0 := by simp [idV]

/-- **The positive line preserves `𝒯`.** -/
theorem trF10_mem (f : telCat.Mor) : (telValF.comp (trF (1, 0))).morMap f ∈ telMor := by
  have hf : (show SMor from (show telMor from f).1).β = idV (show SMor from (show telMor from f).1).n :=
    (show telMor from f).2
  change blk2 (show SMor from (show telMor from f).1).N (show SMor from (show telMor from f).1).n (show SMor from (show telMor from f).1).β (idV 0) =
    idV ((show SMor from (show telMor from f).1).n + 0)
  rw [blk2_zero_right (show SMor from (show telMor from f).1).sβ _ (idV_zero_apply), hf, Nat.add_zero]

/-- **The line on `𝒯`.** -/
def lineTF : ContArrowFunctor telCat telCat := wideLift (telValF.comp (trF (1, 0))) trF10_mem

/-- **Positive stages intertwine the lines strictly.** -/
theorem stageT_line (k : ℕ) : (trU 1).comp (stageT (k + 1)) = (stageT (k + 1)).comp lineTF := by
  have e := stage_line_eq k
  refine ContArrowFunctor.ext' (funext fun a => ?_) (funext fun f => Subtype.ext ?_)
  · have h := congrArg (fun F : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat =>
      F.obMap a) e
    exact h
  · have h := congrArg (fun F : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat =>
      F.morMap f) e
    exact h

/-- The line action on `H_q(B_sing 𝒯)`. -/
def tLineH (q : ℕ) : HTc q →ₗ[ℤ] HTc q := (SSet.homologyMap lineTF.singNerveMap (ModuleCat.of ℤ ℤ) q).hom

theorem tLeg_line (q k : ℕ) : tLeg q (k + 1) ∘ₗ uLineHq q = tLineH q ∘ₗ tLeg q (k + 1) := by
  have e := congrArg (fun Φ => SSet.homologyMap (ContArrowFunctor.singNerveMap Φ) (ModuleCat.of ℤ ℤ) q)
    (stageT_line k)
  simp only [ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp] at e
  exact congrArg ModuleCat.Hom.hom e

/-- **The comparison intertwines the lines.** -/
theorem tDesc_line (q : ℕ) (y : HT q) : tDesc q (lineTelH q y) = tLineH q (tDesc q y) := by
  obtain ⟨k, x, hx⟩ := (seqData_uLine q).2.2.1 y
  have h1 := pow_shift (seqData_uLine q) hx 1
  have h2 : (lineTelH q ^ (k + 1)) (lineTelH q y) = uLineLoc q (uLineHq q ((uLineH q ^ 1) x)) := by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, h1]
    exact (LinearMap.congr_fun (seqData_uLine q).1 _).symm
  rw [tDesc_spec q h2, tDesc_spec q h1]
  exact LinearMap.congr_fun (tLeg_line q k) _

theorem tDesc_line_pow (q j : ℕ) (y : HT q) : tDesc q ((lineTelH q ^ j) y) = (tLineH q ^ j) (tDesc q y) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, tDesc_line, ih]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

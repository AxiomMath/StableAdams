module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.ConeAction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block-diagonal group as a genuine (right) action on block strings

* `coneLin_trans`, `coneLin_refl`: functoriality of the cone map `coneLin`;
* `rowLin_mul`, `rowLin_one`: `v ↦ v M` is a right action;
* **`strAct`** and the instance `MulAction (∀ b, GL_{d_b})ᵐᵒᵖ (BStr d)`: `op g • x = (b ↦ coneLin (rowLin (g b)) (x b))`;
* **`continuous_strAct`**: the action is jointly continuous (instance `ContinuousSMul`).

This is the group-action clause of the `∏ GL_{d_b}`-quotient in the framed W-object.
-/

open Topology unitInterval MulOpposite
open StableAdams.SimplicialSpaceRealization (MCone mcMk MRel)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {k : ℕ}

lemma coneLin_trans (a b : (V k) ≃L[ℂ] (V k)) (x : MCone (iota k)) :
    coneLin (a.trans b) x = coneLin b (coneLin a x) := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | c | ⟨u, τ⟩ <;> rfl

lemma coneLin_refl (x : MCone (iota k)) : coneLin (ContinuousLinearEquiv.refl ℂ (V k)) x = x := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | c | ⟨u, τ⟩ <;> rfl

lemma rowLin_mul (g h : GL (Fin k) ℂ) : rowLin (g * h) = (rowLin g).trans (rowLin h) := by
  ext v i
  simp [rowLin_apply, Matrix.vecMul_vecMul]

lemma rowLin_one : rowLin (1 : GL (Fin k) ℂ) = ContinuousLinearEquiv.refl ℂ (V k) := by
  ext v i
  simp [rowLin_apply]

variable {n : ℕ} (d : Fin n → ℕ)

/-- The block-diagonal group. -/
abbrev BGL := ∀ b, GL (Fin (d b)) ℂ

/-- **The block-diagonal row action on block strings.** -/
def strAct (g : BGL d) (x : BStr d) : BStr d := fun b => coneLin (rowLin (g b)) (x b)

instance strMulAction : MulAction (BGL d)ᵐᵒᵖ (BStr d) where
  smul g x := strAct d (unop g) x
  one_smul x := by
    funext b
    show coneLin (rowLin (1 : GL (Fin (d b)) ℂ)) (x b) = x b
    rw [rowLin_one, coneLin_refl]
  mul_smul g h x := by
    funext b
    show coneLin (rowLin ((unop h * unop g) b)) (x b) = coneLin (rowLin (unop g b)) (coneLin (rowLin (unop h b)) (x b))
    rw [Pi.mul_apply, rowLin_mul, coneLin_trans]

lemma smul_str (g : (BGL d)ᵐᵒᵖ) (x : BStr d) (b : Fin n) :
    (g • x) b = coneLin (rowLin (unop g b)) (x b) := rfl

set_option maxHeartbeats 1000000 in
/-- **The block-diagonal action is jointly continuous.** -/
theorem continuous_strAct : Continuous fun p : (BGL d)ᵐᵒᵖ × BStr d => p.1 • p.2 := by
  refine continuous_pi fun b => ?_
  have hg : Continuous fun p : (BGL d)ᵐᵒᵖ × BStr d => (unop p.1) b :=
    (continuous_apply b).comp (continuous_unop.comp continuous_fst)
  have hx : Continuous fun p : (BGL d)ᵐᵒᵖ × BStr d => (p.2 b : MCone (iota (d b))) :=
    (continuous_apply b).comp continuous_snd
  exact ((continuous_coneAct (k := d b)).comp (hg.prodMk hx) :)

instance : ContinuousSMul (BGL d)ᵐᵒᵖ (BStr d) := ⟨continuous_strAct d⟩

variable (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n)) (hmem : ∀ l i, l ∈ C l i)
  (hmono : ∀ l (i : Fin (m l)), C l i.castSucc ⊆ C l i.succ) (hzero : ∀ l, C l 0 = {l})

end StableAdams.ArithmeticFractureSquare.Coherent

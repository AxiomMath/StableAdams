module

public import StableAdams.Topology.Grassmannian.DirectSum.Interleaved
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.Topology.Grassmannian.FrameBundle
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinate swap and commutativity of interleaving

* `qInf_surjective`: the map `qInf : Finf n → Ginf n` is surjective;
* `swapIdx`: the coordinate swap `2a ↔ 2a+1`, an involution that changes parity and preserves the half
  (`swapIdx_swapIdx`, `swapIdx_parity`, `swapIdx_div`);
* `ilGfun_comm`: `ilGfun B A` is `ilGfun A B` conjugated by the coordinate swap.
-/

noncomputable section

open Matrix Topology Function

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n m : ℕ}

/-! ### Surjectivity of `q∞` -/

theorem qInf_surjective : Surjective (qInf : Finf n → Ginf n) := by
  intro P
  obtain ⟨N, P', rfl⟩ := Union.exists_stg _ P
  obtain ⟨V, hV⟩ := q_surjective P'
  exact ⟨stgF n N V, by rw [qInf_stg, hV]⟩

/-! ### Commutativity is the coordinate swap -/

/-- The coordinate swap `2a ↔ 2a+1`. -/
def swapIdx (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

theorem swapIdx_parity (i : ℕ) : (swapIdx i % 2 = 0) ↔ ¬ (i % 2 = 0) := by
  unfold swapIdx; split_ifs <;> omega

theorem swapIdx_div (i : ℕ) : swapIdx i / 2 = i / 2 := by
  unfold swapIdx; split_ifs <;> omega

theorem swapIdx_swapIdx (i : ℕ) : swapIdx (swapIdx i) = i := by
  unfold swapIdx; split_ifs <;> omega

/-- **`Q ⊕ P` is `P ⊕ Q` conjugated by the coordinate swap.** -/
theorem ilGfun_comm (A B : ℕ → ℕ → ℂ) (i j : ℕ) : ilGfun B A i j = ilGfun A B (swapIdx i) (swapIdx j) := by
  have hi := swapIdx_parity i
  have hj := swapIdx_parity j
  simp only [ilGfun, swapIdx_div]
  by_cases hp : i % 2 = 0 <;> by_cases hq : j % 2 = 0 <;> simp_all

end StableAdams.ConnectiveComplexKTheory.KGeom

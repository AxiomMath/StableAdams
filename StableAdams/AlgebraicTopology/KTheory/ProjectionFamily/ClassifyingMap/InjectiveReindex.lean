module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.CoordinateReindex
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reindexing along an arbitrary injective coordinate map

**`homotopic_of_inj`**: if `σ : ℕ → ℕ` is injective, `f'` has the same rank as `f`, vanishes off `range σ` and satisfies
`f' (σ a) (σ b) = f a b`, then `f ≃ f'`. The inverse, decidable range and stage bound of the `CoordInj` are obtained
classically from injectivity (`injInj`), and `homotopic_of_conj` applies.
-/

noncomputable section

open Function StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

open Classical in
/-- The coordinate map of an injection. -/
def injInj (σ : ℕ → ℕ) (hσ : Injective σ) : CoordInj where
  σ := σ
  σinv := Function.invFun σ
  R i := decide (∃ a, σ a = i)
  hR i := by simp
  hinv := Function.leftInverse_invFun hσ
  S N := (Finset.range N).sup σ + 1
  hS N a h := Nat.lt_succ_of_le (Finset.le_sup (f := σ) (Finset.mem_range.2 h))

/-- **Reindexing along an injection is homotopic to the identity.** -/
theorem homotopic_of_inj {X : Type} [TopologicalSpace X] [CompactSpace X] (σ : ℕ → ℕ) (hσ : Injective σ)
    (f f' : C(X, MS)) (hr : ∀ x, (f' x).1 = (f x).1)
    (hz : ∀ x I J, ((∀ a, σ a ≠ I) ∨ (∀ a, σ a ≠ J)) → (f' x).2.1 I J = 0)
    (hv : ∀ x a b, (f' x).2.1 (σ a) (σ b) = (f x).2.1 a b) : f.Homotopic f' := by
  classical
  refine homotopic_of_conj (injInj σ hσ) f f' hr fun x => funext fun I => funext fun J => ?_
  unfold CoordInj.conjZ
  by_cases hI : ∃ a, σ a = I
  · by_cases hJ : ∃ a, σ a = J
    · obtain ⟨a, rfl⟩ := hI
      obtain ⟨b, rfl⟩ := hJ
      have hRa : (injInj σ hσ).R (σ a) = true := by simp [injInj]
      have hRb : (injInj σ hσ).R (σ b) = true := by simp [injInj]
      rw [ite_eq_left ⟨hRa, hRb⟩, hv x a b]
      change _ = (f x).2.1 (Function.invFun σ (σ a)) (Function.invFun σ (σ b))
      rw [Function.leftInverse_invFun hσ a, Function.leftInverse_invFun hσ b]
    · have hRJ : (injInj σ hσ).R J ≠ true := by simpa [injInj] using hJ
      rw [ite_eq_right (fun h => hRJ h.2)]
      exact hz x I J (Or.inr fun a ha => hJ ⟨a, ha⟩)
  · have hRI : (injInj σ hσ).R I ≠ true := by simpa [injInj] using hI
    rw [ite_eq_right (fun h => hRI h.1)]
    exact hz x I J (Or.inl fun a ha => hI ⟨a, ha⟩)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams

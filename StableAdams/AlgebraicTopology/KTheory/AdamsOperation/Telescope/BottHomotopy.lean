module

public import Mathlib.Tactic.TypeStar
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two `if`–`then`–`else` evaluation lemmas

`ite_T` and `ite_F` evaluate `if c then x else y` when `c` holds, respectively when it fails.
-/

noncomputable section

open Matrix Set Topology unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

theorem ite_T {α : Sort*} {c : Prop} [Decidable c] (h : c) (x y : α) : (if c then x else y) = x := by simp [h]

theorem ite_F {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (x y : α) : (if c then x else y) = y := by simp [h]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

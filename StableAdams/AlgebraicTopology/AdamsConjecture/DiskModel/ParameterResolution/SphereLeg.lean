module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.ExtensionByZero
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A unit law for block sums of matrix entries

`blk_zero_left`: the block sum after `0` coordinates, `Graded.blk 0`, of the zero matrix with `B` is
`B`.
-/

open Topology unitInterval StableAdams.ConnectiveComplexKTheory CategoryTheory
open Matrix

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

lemma blk_zero_left (B : ℕ → ℕ → ℂ) : Graded.blk 0 (fun _ _ => 0) B = B := by
  funext k l
  simp [Graded.blk]

end StableAdams.ArithmeticFractureSquare.Coherent

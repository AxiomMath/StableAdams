module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-!
# Rank identifications

Named rank equalities, so that every equality transport
between graded pieces uses one proof term.
-/

namespace StableAdams.AlgebraicPermutativeCategories

/-- The rank identification `i + k + j = i + (j + k)` used in the hexagon. -/
theorem rankHex (i j k : ℕ) : i + k + j = i + (j + k) := by omega

end StableAdams.AlgebraicPermutativeCategories

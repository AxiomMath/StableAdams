module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplexCategory

@[expose] public section

/-!
# Monomorphic latching maps of cosimplicial simplicial sets

For a cosimplicial simplicial set `G`, the latching map `L^n G → G^n` (colimit over proper faces) is a
monomorphism provided every face map `G(a)` is degreewise injective and any two simplices of proper
faces with the same image come from a common smaller face. Colimits in `SSet` are computed degreewise,
so every latching simplex is represented on a single face, and two representatives with one image are
identified through the common face.

Generic ingredient of the Reedy-cofibrancy clause of `pinched-cube-normal-forms`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace LatchMono


local notation "R" => SimplexReedy.reedy

/-- The latching objects of `[n]`: proper injective faces. -/
abbrev LObj (n : ℕ) := Reedy.LatchObj (monomorphisms SimplexCategory) ⦋n⦌

end LatchMono

end StableAdams.SectionedFibrationClassification

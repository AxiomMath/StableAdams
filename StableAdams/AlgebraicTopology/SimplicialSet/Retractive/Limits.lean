module

public import StableAdams.AlgebraicTopology.HomotopyLimit.RetractiveBar.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.RetractiveBar.ModelCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
open StableAdams.ArithmeticFractureSquare.RetBar
noncomputable section
set_option maxHeartbeats 1600000
namespace StableAdams.RetractiveCofiber.RetractiveBarRealization

variable (B : SSet.{0})
instance retHasLimits : HasLimitsOfSize.{0,0} (Ret B) :=
  Adjunction.has_limits_of_equivalence (retEquivUnder (B := B)).functor
instance retHasColimits : HasColimitsOfSize.{0,0} (Ret B) :=
  Adjunction.has_colimits_of_equivalence (retEquivUnder (B := B)).functor

variable (J : Type) [PartialOrder J] [Finite J]

end StableAdams.RetractiveCofiber.RetractiveBarRealization

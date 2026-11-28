module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
public import Mathlib.AlgebraicTopology.SingularSet
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizations have CW type

Every geometric realization `|K|` has the homotopy type of a classical CW complex in the exact
sense of `StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType`: indeed `|K|` itself carries a
classical `Topology.CWComplex` structure on `Set.univ`, with cells the nondegenerate simplices
(`StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex`).
-/

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.RealizationCWType

/-- Every realization has CW type. -/
theorem hasCWType_toTop (K : SSet.{u}) : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (SSet.toTop.obj K) :=
  StableAdams.GammaSpaceHomotopyTheory.RealizationCW.hasCWType K

end StableAdams.GammaSpaceHomotopyTheory.RealizationCWType

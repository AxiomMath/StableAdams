module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.CommaContractible
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpaceUniverseLift
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev constantRank := (Functor.const Iterates).obj liftedIntegerGamma.nabla

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

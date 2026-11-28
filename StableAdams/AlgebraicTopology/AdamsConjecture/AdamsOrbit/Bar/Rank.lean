module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.CommaContractible
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpaceUniverseLift
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateDiagram
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SequentialMappingCone.SequentialCone

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev base :=
  StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p
    (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

private abbrev markRank := zeroSpectrumIntegralRank (base p q)

private abbrev markedNonnegativeDiagram :=
  (AsSmall.down : AsSmall.{1} Iterates ⥤ Iterates) ⋙
    iterateDiagram (fractureAdamsOperation p q : Spectrum.Hom _ _)

abbrev monoidIntegralRankDiagram : AsSmall.{1} Iterates ⥤ Spectrum.{1} :=
  (Functor.const _).obj liftedIntegerGamma.nabla

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

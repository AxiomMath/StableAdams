module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.FundamentalGroup
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Generator

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
open private fibre a b realizationHomeo realized_square from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private abbrev rankOne := RankOneFractureZero.rankOne
private abbrev originalBase :=
  (RankOneFractureZero.base p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).E
private abbrev originalAdams :=
  (RankOneFractureZero.adams p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f
private abbrev originalDerived :=
  StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj (parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1})
    (𝟙 (originalBase p q).nabla) (GammaSpace.nablaMap (originalAdams p q)))
private abbrev markedKappa := kappa p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev Q := kappaQ p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev E := (placMarkedLocalizedRankOneTorusHomeo p q : C(Torus (a p q),Torus (b p q)))
private abbrev raw := (markedKappa p q).comp (E p q)

/-- The actual rank-one localized source maps into the paper's original
sequential Omega replacement by the whole original comparison. -/
def placMarkedLocalizedRankOneToOriginalOrbitOmega :=
  (Q p q).comp (E p q)

private abbrev anchorPath (x : SSet.toTop.obj (fibre p q)) :
    Path (RealizationPiZero.vertex (closedVertex p q hpq)) x := by
  letI := placMarkedLocalizedRankOneFibre_simplyConnected p q hpq
  exact PathConnectedSpace.somePath _ _

end StableAdams.PLocalStableAdamsConjecture

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.CoequalizerComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open WalkingParallelPair WalkingParallelPairHom

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev barRepIso (X : WalkingParallelPair ⥤ Stable.{1}) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _ (replacementBarMap_weak X)

def pairBarToDerived (X : WalkingParallelPair ⥤ Stable.{1}) :=
  (barRepIso X).inv ≫ Ho.map (replacementBarToDerived X)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev M := AsSmall.down ⋙ iterateDiagram (fractureAdamsOperation p q : Spectrum.Hom _ _)
private abbrev reindexIso := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _
  (markedBarSpectrumReindex_stableWeak p q)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

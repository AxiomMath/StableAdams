module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Map
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Augmentation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open WalkingParallelPair WalkingParallelPairHom

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

abbrev pairDown : AsSmall.{1} WalkingParallelPair ⥤ WalkingParallelPair := AsSmall.down

def twoArrowBarAugmentation (X : WalkingParallelPair ⥤ Stable.{1}) :
    barSpectrum (pairDown ⋙ X) ⟶ (coequalizerFunctor.obj X : Spectrum.{1}) :=
  barSpectrumDesc ((Cocone.ofCofork (F := X)
    (coequalizer.cofork (X.map left) (X.map right))).whisker pairDown)

def replacementBarToDerived (X : WalkingParallelPair ⥤ Stable.{1}) :
    barSpectrum (pairDown ⋙ replacementFunctor.obj X) ⟶ (derivedFunctor.obj X : Spectrum.{1}) :=
  twoArrowBarAugmentation (replacementFunctor.obj X)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

abbrev markedPairDiagram := parallelPairToIterates ⋙ markedIterateDiagram p q

set_option maxHeartbeats 2400000
abbrev markedMonoidBar := barSpectrum (AsSmall.down ⋙ iterateDiagram (fractureAdamsOperation p q : Spectrum.Hom _ _))

/-- The common source is the reduced spectrum bar of the projective replacement. -/
def markedOrbitBarSpan :
    barSpectrum (pairDown ⋙ replacementFunctor.obj (markedPairDiagram p q)) ⟶ markedMonoidBar p q :=
  barSpectrumMap (Functor.whiskerLeft pairDown (augmentation.app (markedPairDiagram p q))) ≫
    barSpectrumReindex (AsSmall.down ⋙ iterateDiagram (fractureAdamsOperation p q : Spectrum.Hom _ _)) largePair

theorem markedOrbitBarSpan_weak : Spectrum.IsStableWeakEquivalence (markedOrbitBarSpan p q) :=
  RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (replacementBarMap_weak (markedPairDiagram p q))
    (markedBarSpectrumReindex_stableWeak p q)

def markedOrbitBarIso_of_augmentation_weak
    (h : Spectrum.IsStableWeakEquivalence (replacementBarToDerived (markedPairDiagram p q))) :
    Ho.obj (markedMonoidBar p q) ≅ Ho.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}) :=
  (Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _ (markedOrbitBarSpan_weak p q)).symm ≪≫
    Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _ h ≪≫ Ho.mapIso (markedIterateDerivedIso p q)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

module

import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.CoequalizerComparison
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.ReindexNaturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Augmentation

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private pairBarFunctor from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Naturality

theorem pairBarMap_stableWeak_of_objectwise {X Y : WalkingParallelPair ⥤ Stable.{1}}
    (f : X ⟶ Y) (hf : ∀ i, IsStableWeakEquivalence (f.app i)) :
    IsStableWeakEquivalence (barSpectrumMap (Functor.whiskerLeft pairDown f)) := by
  let W := RelativeCategoryHammocks.stableWeakEquivalences.{1}
  have hrep : W (pairBarFunctor.map (replacementFunctor.map f)) := by
    apply IsStableWeakEquivalence.of_comp_left (replacementBarToDerived_weak Y)
    exact (twoArrowBarAugmentation_natural (replacementFunctor.map f)) ▸
      (W.comp_mem _ _ (replacementBarToDerived_weak X) (derivedFunctor_weak f hf))
  have w := congrArg (fun t => pairBarFunctor.map t) (augmentation.naturality f)
  rw [pairBarFunctor.map_comp, pairBarFunctor.map_comp] at w
  apply IsStableWeakEquivalence.of_comp_right (replacementBarMap_weak X)
  exact w ▸ W.comp_mem _ _ hrep (replacementBarMap_weak Y)

theorem iterateBarMap_stableWeak_of_objectwise {F G : Iterates ⥤ Spectrum.{1}} (α : F ⟶ G)
    (hα : ∀ i, IsStableWeakEquivalence (α.app i)) :
    IsStableWeakEquivalence (barSpectrumMap (Functor.whiskerLeft (AsSmall.down : AsSmall.{1} Iterates ⥤ _) α)) := by
  let down : AsSmall.{1} Iterates ⥤ Iterates := AsSmall.down
  let β := Functor.whiskerLeft down α
  let X := down ⋙ F
  let Y := down ⋙ G
  have h := pairBarMap_stableWeak_of_objectwise (Functor.whiskerLeft parallelPairToIterates α)
    (fun i => hα (parallelPairToIterates.obj i))
  apply IsStableWeakEquivalence.of_comp_right (barSpectrumReindex_stableWeak X largePair largePairComma_contractible)
  rw [barSpectrumReindex_natural largePair β]
  exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ h
    (barSpectrumReindex_stableWeak Y largePair largePairComma_contractible)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

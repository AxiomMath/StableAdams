module

import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Naturality
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarComparison
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Augmentation

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private pairBarFunctor from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Naturality
open private pairBar_isIso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarComparison

abbrev twoArrowBarFunctor := pairBarFunctor

private def pairComparison (X : WalkingParallelPair ⥤ Stable.{1}) :
    (twoArrowBarFunctor ⋙ Ho).obj X ≅ (derivedFunctor ⋙ Ho).obj X := by
  letI := pairBar_isIso X (replacementBarToDerived_weak X)
  exact asIso (pairBarToDerived X)

/-- The pointed two-arrow bar followed by localization computes the derived coequalizer
naturally in the entire parallel-pair diagram. -/
def pairBarDerivedIso : twoArrowBarFunctor ⋙ Ho ≅ derivedFunctor ⋙ Ho :=
  NatIso.ofComponents pairComparison (fun f => pairBarToDerived_natural f)

abbrev restrictIteratePair : (Iterates ⥤ Spectrum.{1}) ⥤ (WalkingParallelPair ⥤ Stable.{1}) :=
  (Functor.whiskeringLeft _ _ _).obj parallelPairToIterates

private abbrev down : AsSmall.{1} Iterates ⥤ Iterates := AsSmall.down

abbrev iterateBarFunctor : (Iterates ⥤ Spectrum.{1}) ⥤ Spectrum.{1} :=
  (Functor.whiskeringLeft _ _ _).obj down ⋙ barSpectrumFunctor

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.DerivedCoequalizerIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.AdamsOperation
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ParallelPairComparison
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.HomotopyCommutativeSquare
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Augmentation

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray WalkingParallelPair WalkingParallelPairHom

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open private markedSpectrum from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev markedPair := adamsPair (fractureAdamsOperation p q)
private abbrev replacement := placMarkedPairReplacement p q
private abbrev source := (replacement p q).obj zero
private abbrev target := (replacement p q).obj one
private abbrev leftArrow := (replacement p q).map left
private abbrev rightArrow := (replacement p q).map right

variable (s : Ho.obj (markedSpectrum p q : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}))

private abbrev strictAdams := placStrictConjAdams p q s
private abbrev strictTargetMap := placMarkedPairToKuComparison p q s
private abbrev strictSourceMap := leftArrow p q ≫ strictTargetMap p q s

private def replacementParallelIso :
    replacement p q ≅ parallelPair (leftArrow p q) (rightArrow p q) :=
  parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)

private abbrev leftCylinder : Spectrum.tensor (source p q) interval ⟶ placKuBifibrant p :=
  StableAdams.HomotopyCoequalizerCylinder.intervalProjection (source p q) ≫ strictSourceMap p q s

private def rightCylinder : Spectrum.tensor (source p q) interval ⟶ placKuBifibrant p :=
  (placMarkedPairToKuComparison_rightTensor p q s).choose

private theorem leftCylinder_endpoint (i : Fin 2) :
    tensorEndpoint (source p q) i ≫ leftCylinder p q s = strictSourceMap p q s := by
  unfold leftCylinder
  rw [← Category.assoc, StableAdams.HomotopyCoequalizerCylinder.endpoint_projection, Category.id_comp]

private theorem rightCylinder_zero :
    tensorEndpoint (source p q) 0 ≫ rightCylinder p q s =
      rightArrow p q ≫ strictTargetMap p q s :=
  (placMarkedPairToKuComparison_rightTensor p q s).choose_spec.1

private theorem rightCylinder_one :
    tensorEndpoint (source p q) 1 ≫ rightCylinder p q s =
      strictSourceMap p q s ≫ strictAdams p q s :=
  (placMarkedPairToKuComparison_rightTensor p q s).choose_spec.2

private abbrev localizedPairBar := twoArrowBarFunctor ⋙ Ho

private def formattedBarIso : localizedPairBar.obj (replacement p q) ≅
    localizedPairBar.obj (parallelPair (leftArrow p q) (rightArrow p q)) :=
  localizedPairBar.mapIso (replacementParallelIso p q)

private def strictSquareBarIso :
    localizedPairBar.obj (parallelPair (leftArrow p q) (rightArrow p q)) ≅
      localizedPairBar.obj (adamsPair (strictAdams p q s)) :=
  pairBarSquareIso (leftArrow p q) (rightArrow p q) (𝟙 _) (strictAdams p q s)
    (strictSourceMap p q s) (strictTargetMap p q s)
    (placMarkedPairToKuComparison_leftWeak p q s) (placMarkedPairToKuComparison_weak p q s)
    (leftCylinder p q s) (rightCylinder p q s) (leftCylinder_endpoint p q s 0)
    (rightCylinder_zero p q s) ((leftCylinder_endpoint p q s 1).trans (Category.comp_id _).symm)
    (rightCylinder_one p q s)

private def replacementToNamedIso :
    localizedPairBar.obj (replacement p q) ≅ Ho.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (replacementBarToDerived (markedPair p q)) (replacementBarToDerived_weak _)

/-- The derived marked coequalizer and the derived coequalizer of the strict
bifibrant underlined operation, compared through the marked projective pair. -/
def placProjectiveStrictOrbitIso :
    Ho.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}) ≅
      Ho.obj (homotopyOrbits (placStrictConjAdams p q s) : Spectrum.{1}) :=
  (replacementToNamedIso p q).symm ≪≫ formattedBarIso p q ≪≫ strictSquareBarIso p q s ≪≫
    pairBarDerivedIso.app (adamsPair (strictAdams p q s))

end StableAdams.PLocalStableAdamsConjecture

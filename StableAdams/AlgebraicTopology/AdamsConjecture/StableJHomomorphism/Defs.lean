module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.RankPullback
public import StableAdams.AlgebraicTopology.Picard.Even.HomotopyPullback
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.ConnectiveComplexKTheory.HZ.Postnikov StableAdams.AlgebraicPermutativeCategories.RankLocal
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable (p : ℕ) [Fact p.Prime]

abbrev Ho : Spectrum.{1} ⥤ RelativeCategoryHammocks.stableWeakEquivalences.{1}.Localization := rowRankQ

abbrev kuLocalRankPullback : SpQ.{1} := rankGammaHPullback p

abbrev kuUnderlineToHZ : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ⟶ Ho.obj liftedIntegerGamma.nabla :=
  rankGammaHPullbackIntegral p

abbrev picEven : SpQ.{1} := StableAdams.EvenPicardSpectrum.evenPicard p

abbrev picEvenProjection :
    picEven p ⟶ spQ (StableAdams.PicardGammaSpace.PicardSpectrum.spectrum
      (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) :=
  StableAdams.EvenPicardSpectrum.evenProjection p

variable {p}

abbrev kuOrbits (ψ : kuLocalRankPullback p ⟶ kuLocalRankPullback p) : Spectrum.{1} :=
  StableAdams.FreeSequentialSpectra.parallelCylinder
    (𝟙 (kuLocalRankPullback p : Spectrum.{1})) (ψ : (kuLocalRankPullback p : Spectrum.{1}) ⟶ kuLocalRankPullback p)

abbrev kuOrbitsIncl (ψ : kuLocalRankPullback p ⟶ kuLocalRankPullback p) :
    (kuLocalRankPullback p : Spectrum.{1}) ⟶ kuOrbits ψ :=
  StableAdams.FreeSequentialSpectra.base _ _

end StableAdams.PLocalStableAdamsConjecture

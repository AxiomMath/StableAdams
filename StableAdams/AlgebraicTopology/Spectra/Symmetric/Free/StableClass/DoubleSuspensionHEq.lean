module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.DoubleSuspension
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Qs
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ConnectiveComplexKTheory.HZ
attribute [-instance] CategoryTheory.catToReflQuiver

theorem free_double_class_heq (E : SymmetricSpectrum) (hK : IsLevelKan E)
    (f₂ : (freeSpectrum 2).obj (sphK 2 (𝟙_ PointedSSet.{0})) ⟶ E)
    (a₀ : 𝟙_ PointedSSet.{0} ⟶ (evSpectrum 0).obj E)
    (a₁ : sphK 1 (𝟙_ PointedSSet.{0}) ⟶ (evSpectrum 1).obj E)
    (h₁ : HEq a₁ (PointedSSet.circle ◁ a₀ ≫ circStruct E 0))
    (h₂ : HEq ((freeSpectrumAdj 2).homEquiv _ E f₂)
      (PointedSSet.circle ◁ a₁ ≫ circStruct E 1)) :
    derivedSphereHGEquiv 2 2 hK (SSet.π₀.mk (vtxOf _ E ((eUnit _).hom ≫ f₂))) =
    (forgetSeq.obj E).suspMap 1 1 ((forgetSeq.obj E).suspMap 0 0
      (pt0 (RealizationPiZero.vertex (vertU a₀)))) :=
  free_double_class E hK f₂ a₀ a₁ (eq_of_heq h₁) (eq_of_heq h₂)

end StableAdams.EilenbergMacLanePiZero

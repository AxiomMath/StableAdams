module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.DoubleSuspensionLoopPoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.SphereEquivVertex
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 600000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Qs
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ConnectiveComplexKTheory.HZ
attribute [-instance] CategoryTheory.catToReflQuiver

theorem free_double_class (E : SymmetricSpectrum) (hK : IsLevelKan E)
    (f₂ : (freeSpectrum 2).obj (sphK 2 (𝟙_ PointedSSet.{0})) ⟶ E)
    (a₀ : 𝟙_ PointedSSet.{0} ⟶ (evSpectrum 0).obj E)
    (a₁ : sphK 1 (𝟙_ PointedSSet.{0}) ⟶ (evSpectrum 1).obj E)
    (h₁ : a₁ = PointedSSet.circle ◁ a₀ ≫ circStruct E 0)
    (h₂ : (freeSpectrumAdj 2).homEquiv _ E f₂ =
      PointedSSet.circle ◁ a₁ ≫ circStruct E 1) :
    derivedSphereHGEquiv 2 2 hK (SSet.π₀.mk (vtxOf _ E ((eUnit _).hom ≫ f₂))) =
    (forgetSeq.obj E).suspMap 1 1 ((forgetSeq.obj E).suspMap 0 0
      (pt0 (RealizationPiZero.vertex (vertU a₀)))) := by
  rw [derivedSphereHGEquiv_vertex]
  exact double_structure_point E a₀ a₁ ((freeSpectrumAdj 2).homEquiv _ E f₂) h₁ h₂

theorem lamKIter_two :
    lamKIter 0 2 (𝟙_ PointedSSet.{0}) =
      lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ lamK 0 (𝟙_ PointedSSet.{0}) := by
  change lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫
    (lamK 0 (𝟙_ PointedSSet.{0}) ≫ 𝟙 _) = _
  exact congrArg (fun z => lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ z)
    (Category.comp_id (lamK 0 (𝟙_ PointedSSet.{0})))

end StableAdams.EilenbergMacLanePiZero

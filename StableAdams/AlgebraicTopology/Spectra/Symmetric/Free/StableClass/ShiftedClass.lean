module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.DoubleSuspension
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.DoubleSuspensionHEq
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.AdjunctSphereHEq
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


theorem shifted_free_class (E : SymmetricSpectrum) (hK : IsLevelKan E)
    (f : (freeSpectrum 0).obj (𝟙_ PointedSSet.{0}) ⟶ E) :
    derivedSphereHGEquiv 2 2 hK
      (SSet.π₀.mk (vtxOf _ E
        ((eUnit _).hom ≫ lamKIter 0 2 (𝟙_ PointedSSet.{0}) ≫ f))) =
    (forgetSeq.obj E).suspMap 1 1 ((forgetSeq.obj E).suspMap 0 0
      (pt0 (RealizationPiZero.vertex
        (vertU ((freeSpectrumAdj 0).homEquiv _ E f))))) := by
  have h := free_double_class_heq E hK
    (lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ lamK 0 (𝟙_ PointedSSet.{0}) ≫ f)
    ((freeSpectrumAdj 0).homEquiv _ E f)
    ((freeSpectrumAdj 1).homEquiv _ E (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f))
    (sphere_zero_adjunct_heq E f)
    (sphere_one_adjunct_heq E (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f))
  have hf : lamKIter 0 2 (𝟙_ PointedSSet.{0}) ≫ f =
      lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ lamK 0 (𝟙_ PointedSSet.{0}) ≫ f :=
    (congrArg (fun z => z ≫ f) lamKIter_two).trans
      (Category.assoc _ _ _)
  exact (congrArg (fun (g : (freeSpectrum 2).obj (sphK 2 (𝟙_ PointedSSet.{0})) ⟶ E) => derivedSphereHGEquiv 2 2 hK
    (SSet.π₀.mk (vtxOf _ E ((eUnit _).hom ≫ g)))) hf).trans h

end StableAdams.EilenbergMacLanePiZero

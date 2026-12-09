module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.AddEquiv
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.SphereUnitClass
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitRepresentative
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SphereInverseLevelTwo
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.ShiftedClass
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.ZeroStage
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.UnitMapVertex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite Simplicial
set_option maxHeartbeats 150000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ConnectiveComplexKTheory.HZ StableAdams.EilenbergMacLaneRingSpectrum
open StableAdams.SegalSphereSpectrum.SphereCells
attribute [-instance] CategoryTheory.catToReflQuiver

theorem sphere_stable_class (E : SymmetricSpectrum) (hK : IsLevelKan E)
    (hΩ : IsOmegaSpectrum E) (f : 𝟙_ SymmetricSpectrum ⟶ E) :
    zeroStageEquiv hΩ (derivedSphereHGEquiv 2 2 hK
      (SSet.π₀.mk (vtxOf sphereA E ((eUnit sphereA).hom ≫ sphereW ≫ f)))) =
    (piSeq 0).map f sphereZeroClass := by
  have hf : sphereW ≫ f = lamKIter 0 2 (𝟙_ PointedSSet.{0}) ≫ (freeZeroUnitIso.hom ≫ f) :=
    (congrArg (fun z => z ≫ f) sphereW_eq).trans (Category.assoc _ _ _)
  have h := (congrArg (fun (g : sphereA ⟶ E) => derivedSphereHGEquiv 2 2 hK
      (SSet.π₀.mk (vtxOf sphereA E ((eUnit sphereA).hom ≫ g)))) hf).trans
    (shifted_free_class E hK (freeZeroUnitIso.hom ≫ f))
  exact ((congrArg (zeroStageEquiv hΩ) h).trans (zeroStage_double E hΩ _)).trans
    (free_unit_post_zeroClass f)

theorem normalized_unit_one (R : Type) [CommRing R] :
    normalized R (unitClass (coefficientSpectrum R)) = 1 := by
  rw [normalized_unit_representative, sphere_stable_class]
  change coefficientPiZeroNormalized R
    (((piSeq 0).map (MonObj.one (X := coefficientSpectrum R))).hom sphereZeroClass) = 1
  rw [coefficientPiZeroNormalized_unit, sphereZeroClass_normalized, Int.cast_one]

end StableAdams.EilenbergMacLanePiZero

module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.Iterate
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.AdjunctLevelZeroNormalized
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.AdjunctLevelOneNormalized
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
attribute [-instance] CategoryTheory.catToReflQuiver

theorem freeAdj_source_heq (n : ℕ) {K L : PointedSSet.{0}} (hKL : K = L)
    (E : SymmetricSpectrum) (f : (freeSpectrum n).obj K ⟶ E)
    (g : (freeSpectrum n).obj L ⟶ E) (hfg : HEq f g) :
    HEq ((freeSpectrumAdj n).homEquiv K E f) ((freeSpectrumAdj n).homEquiv L E g) := by
  cases hKL
  cases hfg
  rfl

theorem sphere_zero_adjunct_heq (E : SymmetricSpectrum)
    (f : (freeSpectrum 0).obj (𝟙_ PointedSSet.{0}) ⟶ E) :
    HEq ((freeSpectrumAdj 1).homEquiv (sphK 1 (𝟙_ PointedSSet.{0})) E
      (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f))
    (PointedSSet.circle ◁ ((freeSpectrumAdj 0).homEquiv (𝟙_ PointedSSet.{0}) E f) ≫
      circStruct E 0) :=
  (freeAdj_source_heq 1 (K := sphK 1 (𝟙_ PointedSSet.{0}))
    (L := PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) rfl E
    (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f) (lamK 0 (𝟙_ PointedSSet.{0}) ≫ f) HEq.rfl).trans
      (heq_of_eq (normalized_zero_adjunct E f))

theorem sphere_one_adjunct_heq (E : SymmetricSpectrum)
    (f : (freeSpectrum 1).obj (sphK 1 (𝟙_ PointedSSet.{0})) ⟶ E) :
    HEq ((freeSpectrumAdj 2).homEquiv (sphK 2 (𝟙_ PointedSSet.{0})) E
      (lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ f))
    (PointedSSet.circle ◁ ((freeSpectrumAdj 1).homEquiv (sphK 1 (𝟙_ PointedSSet.{0})) E f) ≫
      circStruct E 1) :=
  (freeAdj_source_heq 2 (K := sphK 2 (𝟙_ PointedSSet.{0}))
    (L := PointedSSet.circle ⊗ sphK 1 (𝟙_ PointedSSet.{0})) rfl E
    (lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ f)
    (lamK 1 (sphK 1 (𝟙_ PointedSSet.{0})) ≫ f) HEq.rfl).trans
      (heq_of_eq (normalized_one_adjunct (sphK 1 (𝟙_ PointedSSet.{0})) E f))

end StableAdams.EilenbergMacLanePiZero

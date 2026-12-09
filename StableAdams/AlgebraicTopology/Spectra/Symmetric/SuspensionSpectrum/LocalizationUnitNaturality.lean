module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LocalizationUnit
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SmashingLocalization StableAdams.LevelToStableHomotopyGroup StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable {A B : PtSSet.{0}}

theorem positiveFreeZeroCentralUnit_naturality (p : ℕ) (f : A ⟶ B) :
    f ≫ positiveFreeZeroCentralUnit p B = positiveFreeZeroCentralUnit p A ≫
      (Rlev 0).map ((LcFun p).map ((Lfree 0).map f)) := by
  have h : (Lfree 0).map f ≫ centralUnit p _ =
      centralUnit p _ ≫ (LcFun p).map ((Lfree 0).map f) := (centralUnitN p).naturality _
  unfold positiveFreeZeroCentralUnit
  rw [← Category.assoc]
  have e : f ≫ (adjN 0).unit.app B = (adjN 0).unit.app A ≫
      (Rlev 0).map ((Lfree 0).map f) := (adjN 0).unit.naturality f
  rw [e, Category.assoc, Category.assoc, ← Functor.map_comp, h]
  exact congrArg (fun g => (adjN 0).unit.app A ≫ g) ((Rlev 0).map_comp _ _)

end StableAdams.EvenPicardSpectrum.MayRectification

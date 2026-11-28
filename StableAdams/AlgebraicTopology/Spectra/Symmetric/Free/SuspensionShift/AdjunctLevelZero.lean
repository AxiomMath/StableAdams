module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SmashCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.Adjunct
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtTop
attribute [-instance] CategoryTheory.catToReflQuiver

theorem lamK_zero (E : SymmetricSpectrum)
    (f : (freeSpectrum 0).obj (𝟙_ PointedSSet.{0}) ⟶ E) :
    type_of% (lamK_adjunct 0 (𝟙_ PointedSSet.{0}) E f) :=
  lamK_adjunct 0 (𝟙_ PointedSSet.{0}) E f

end StableAdams.EilenbergMacLanePiZero

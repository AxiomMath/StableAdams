module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.LoopPoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.AdjunctVertex
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.SpherePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Qs
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ConnectiveComplexKTheory.HZ

attribute [-instance] CategoryTheory.catToReflQuiver

theorem double_structure_point (E : SymmetricSpectrum)
    (a₀ : 𝟙_ PointedSSet.{0} ⟶ (evSpectrum 0).obj E)
    (a₁ : sphK 1 (𝟙_ PointedSSet.{0}) ⟶ (evSpectrum 1).obj E)
    (a₂ : sphK 2 (𝟙_ PointedSSet.{0}) ⟶ (evSpectrum 2).obj E)
    (h₁ : a₁ = PointedSSet.circle ◁ a₀ ≫ circStruct E 0)
    (h₂ : a₂ = PointedSSet.circle ◁ a₁ ≫ circStruct E 1) :
    zerothIterLoopEquiv 2 (rp ((forgetSeq.obj E).E 2))
      (loopPoint 2 ((evSpectrum 2).obj E) (spherePoint 2 ((evSpectrum 2).obj E) a₂)) =
    (forgetSeq.obj E).suspMap 1 1 ((forgetSeq.obj E).suspMap 0 0
      (pt0 (RealizationPiZero.vertex (vertU a₀)))) := by
  rw [h₂]
  erw [spherePoint_succ 1, loopPoint_structure E 1 1, iterLoop_susp_one]
  rw [h₁]
  erw [spherePoint_succ 0, loopPoint_structure E 0 0, iterLoop_susp_zero]
  rw [spherePoint_zero, loopPoint_zero]
  rfl

end StableAdams.EilenbergMacLanePiZero

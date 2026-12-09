module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelZeroStableClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereHom
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory Limits MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ConnectiveComplexKTheory.HZ

theorem zeroStage_apply (E : SymmetricSpectrum) (hΩ : IsOmegaSpectrum E)
    (x : HomotopyGroup (Fin 2) (rp ((forgetSeq.obj E).E 2)).X
      (rp ((forgetSeq.obj E).E 2)).pt) :
    zeroStageEquiv hΩ x =
      (colimit.ι ((forgetSeq.obj E).stableDiagram 0) 0).hom (Additive.ofMul x) := rfl

theorem zeroStage_double (E : SymmetricSpectrum) (hΩ : IsOmegaSpectrum E)
    (x : HomotopyGroup (Fin 0) (rp ((forgetSeq.obj E).E 0)).X
      (rp ((forgetSeq.obj E).E 0)).pt) :
    zeroStageEquiv hΩ ((forgetSeq.obj E).suspMap 1 1 ((forgetSeq.obj E).suspMap 0 0 x)) =
      zeroClass (forgetSeq.obj E) x := rfl

end StableAdams.EilenbergMacLanePiZero

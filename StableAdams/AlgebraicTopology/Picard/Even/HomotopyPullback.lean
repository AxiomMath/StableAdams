module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.PositiveDegrees
public import StableAdams.AlgebraicTopology.Picard.Even.RankMap
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationPositiveDegrees
import StableAdams.AlgebraicTopology.Picard.Even.EilenbergMacLaneHomotopy
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.FibrantObjects
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section
namespace StableAdams.EvenPicardSpectrum

def doubleDegree : RankGroup →* RankGroup where
  toFun a := a * a
  map_one' := one_mul _
  map_mul' a b := mul_mul_mul_comm a b a b

theorem doubleDegree_integer (n : ℤ) :
    doubleDegree (ULift.up (Multiplicative.ofAdd n)) =
      ULift.up (Multiplicative.ofAdd (2 * n)) := by
  change ULift.up (Multiplicative.ofAdd (n + n)) = _
  rw [two_mul]

def doubleGamma : rankGammaTarget ⟶ rankGammaTarget :=
  GrouplikeOmegaSpectrum.toHM (GrouplikeOmegaSpectrum.hmSp RankGroup) (doubleDegree.comp (GrouplikeOmegaSpectrum.hmEval RankGroup))

theorem doubleGamma_coordinate (a : (lev (GrouplikeOmegaSpectrum.hmSp RankGroup) 1).π₀) :
    GrouplikeOmegaSpectrum.hmEval RankGroup
      (SSet.mapπ₀ (PtSSet.toSSet.map (doubleGamma.hom.app (FinPt.of 1))) a) =
        doubleDegree (GrouplikeOmegaSpectrum.hmEval RankGroup a) :=
  GrouplikeOmegaSpectrum.hmEval_toHM (GrouplikeOmegaSpectrum.hmSp RankGroup) (doubleDegree.comp (GrouplikeOmegaSpectrum.hmEval RankGroup)) a

def doubleSpectrum : rankSpectrumTarget ⟶ rankSpectrumTarget :=
  qFunctor.map (nablaFunctor.map doubleGamma)

variable (p : ℕ) [Fact p.Prime]

abbrev evenPicard : SpQ.{1} :=
  Positive.homotopyPullback (spQMap (rankSpectrum p)) (spQMap doubleSpectrum)

abbrev evenProjection : evenPicard p ⟶ spQ (StableAdams.PicardGammaSpace.PicardSpectrum.spectrum
    (presentation p) (monoidalPresentation p)) :=
  Positive.homotopyPullbackFst (spQMap (rankSpectrum p)) (spQMap doubleSpectrum)

theorem evenProjection_positive (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (stableHomotopyGroupMap (evenProjection p :
      ((evenPicard p : SpQ.{1}) : Spectrum.{1}) ⟶ _) q) :=
  Positive.homotopyPullbackFst_pos (spQMap (rankSpectrum p)) (spQMap doubleSpectrum)
    (fun r hr => Positive.sub_of_isZero (rankSpectrumTarget_nonzero_zero r hr))
    (fun r hr => Positive.sub_of_isZero (rankSpectrumTarget_nonzero_zero r hr)) q hq

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

theorem evenPicard_kanOmega : ((evenPicard p : SpQ.{1}) : Spectrum.{1}).IsKanOmegaSpectrum := by
  have hb : fibrations SpQ.{1} (fibRepP Positive.stF (spQMap doubleSpectrum)) :=
    fibration_fibRepP Positive.stF _
  have hp : fibrations SpQ.{1} (evenProjection p) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (spQMap (rankSpectrum p)) (fibRepP Positive.stF (spQMap doubleSpectrum))).flip hb
  have hx : fibrations SpQ.{1} (toZero (StableAdams.PicardGammaSpace.PicardSpectrum.spectrum
      (presentation p) (monoidalPresentation p))) :=
    (fibQ_toZero_iff _).2 (OmegaSpectrumReplacement.isKanOmegaSpectrum_qSpectrum _)
  have h := (fibrations SpQ.{1}).comp_mem _ _ hp hx
  have he : (evenProjection p) ≫ toZero (StableAdams.PicardGammaSpace.PicardSpectrum.spectrum
      (presentation p) (monoidalPresentation p)) = toZero ((evenPicard p : SpQ.{1}) : Spectrum.{1}) :=
    isTerminalZero.hom_ext _ _
  rw [he] at h
  exact (fibQ_toZero_iff _).1 h

end StableAdams.EvenPicardSpectrum

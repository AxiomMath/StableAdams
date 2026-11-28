module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.EvenPicardLift
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.SegalSpectrumLift
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

abbrev sphereMayOperatorBarGamma : GammaSpace.{1} :=
  PicardGamma.gamma (mayOperatorBarFirstProjection (singularLocalTwoSphere p))

theorem originalMayStrictLaws : MayOperatorBarGrothLaws (singularLocalTwoSphere p) :=
  nativeMayGrothLaws (singularLocalTwoSphere p)

theorem originalMayStrictHalfRank_square :
    sphereMayOperatorBarToPicard p (originalMayStrictLaws p) ≫ rankGamma p =
      sphereMayOperatorBarHalfRank p (originalMayStrictLaws p) ≫ doubleGamma :=
  sphereMayOperatorBarHalfRank_square p (originalMayStrictLaws p)

def sphereMayOperatorBarToZeroSection :
    (sphereMayOperatorBarGamma p).nabla ⟶ (mayZeroSectionGamma (singularLocalTwoSphere p)).nabla :=
  GammaSpace.nablaMap (mayOperatorBarAugmentation (singularLocalTwoSphere p))

theorem sphereMayOperatorBarToZeroSection_weak :
    Spectrum.IsStableWeakEquivalence (sphereMayOperatorBarToZeroSection p) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence _
    (mayOperatorBarAugmentation_levelWeak (singularLocalTwoSphere p)))

def rectifiedMayToEvenPicard :
    (sphereMayOperatorBarGamma p).nabla ⟶ (evenPicard p : Spectrum.{1}) :=
  picardBaseLift p (sphereMayOperatorBarToPicard p (originalMayStrictLaws p))
    (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)) (originalMayStrictHalfRank_square p)

theorem rectifiedMayToEvenPicard_evenLift :
    rectifiedMayToEvenPicard p =
      qUnitNat.app (sphereMayOperatorBarGamma p).nabla ≫
        (originalMayEvenPicardLift p (originalMayStrictLaws p) :
          _ ⟶ (evenPicard p : Spectrum.{1})) :=
  rfl

theorem rectifiedMayToEvenPicard_projection :
    rectifiedMayToEvenPicard p ≫ (evenProjection p : (evenPicard p : Spectrum.{1}) ⟶ _) =
      GammaSpace.nablaMap (sphereMayOperatorBarToPicard p (originalMayStrictLaws p)) ≫
        qUnitNat.app (picardGamma p).nabla :=
  picardBaseLift_projection p _ _ _

end StableAdams.EvenPicardSpectrum.MayRectification

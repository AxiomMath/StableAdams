module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.AlgebraicTopology.Picard.Even.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

theorem rectifiedMayToEvenPicard_stableRank (p : ℕ) [Fact p.Prime]
    (x : (sphereMayOperatorBarGamma p).nabla.stableHomotopyGroup 0) :
    evenStableRankEquiv p (stableHomotopyGroupMap (rectifiedMayToEvenPicard p) 0 x) =
      stableHomotopyGroupMap (GammaSpace.nablaMap (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)) ≫
        qUnitNat.app rankGammaTarget.nabla) 0 x := by
  let A := sphereMayOperatorBarGamma p
  let half := sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)
  let full := sphereMayOperatorBarToPicard p (originalMayStrictLaws p)
  let sq := originalMayStrictHalfRank_square p
  let unit := qUnitNat.app A.nabla
  let lift := evenPicardLift p full half sq
  have comp := Positive.comp_fun_eq unit lift (rectifiedMayToEvenPicard p)
    (rectifiedMayToEvenPicard_evenLift p).symm 0
  rw [← congrFun comp x]
  have rank := evenStableRankEquiv_comparison p (picardSquareMap p A full) (rankSquareMap A half)
    (evenRankSquare_spectrum p full half sq) (stableHomotopyGroupMap unit 0 x)
  change _ = stableHomotopyGroupMap (nablaFunctor.map half ≫ qUnitNat.app rankGammaTarget.nabla) 0 x
  refine rank.trans ?_
  exact congrFun (Positive.comp_fun_eq unit (rankSquareMap A half)
    (nablaFunctor.map half ≫ qUnitNat.app rankGammaTarget.nabla)
    (qUnitNat.naturality (nablaFunctor.map half)).symm 0) x

end StableAdams.EvenPicardSpectrum.MayRectification

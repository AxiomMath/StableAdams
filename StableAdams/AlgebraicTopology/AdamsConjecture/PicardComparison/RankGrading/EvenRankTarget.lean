module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable (p : ℕ) [Fact p.Prime]

/-- The strict Γ-space pullback of the actual degree map along doubling. -/
abbrev strictEvenRankGamma : GammaSpace.{1} :=
  pullback (rankGamma p) doubleGamma

abbrev strictEvenRankPicard : strictEvenRankGamma p ⟶ picardGamma p := pullback.fst _ _

abbrev strictEvenRankHalfRank : strictEvenRankGamma p ⟶ rankGammaTarget := pullback.snd _ _

/-- The actual May map into the strict even-rank representative. -/
def originalMayStrictEvenLeg : sphereMayOperatorBarGamma p ⟶ strictEvenRankGamma p :=
  pullback.lift (sphereMayOperatorBarToPicard p (originalMayStrictLaws p))
    (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)) (originalMayStrictHalfRank_square p)

@[reassoc]
theorem originalMayStrictEvenLeg_picard :
    originalMayStrictEvenLeg p ≫ strictEvenRankPicard p =
      sphereMayOperatorBarToPicard p (originalMayStrictLaws p) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem originalMayStrictEvenLeg_halfRank :
    originalMayStrictEvenLeg p ≫ strictEvenRankHalfRank p =
      sphereMayOperatorBarHalfRank p (originalMayStrictLaws p) :=
  pullback.lift_snd _ _ _

/-- Compare the strict Γ-space model to the retained homotopy pullback of
rank spectra using the two actual projections. -/
def strictEvenRankComparison : (strictEvenRankGamma p).nabla ⟶ (evenPicard p : Spectrum.{1}) :=
  picardBaseLift p (strictEvenRankPicard p) (strictEvenRankHalfRank p) pullback.condition

private theorem strictEvenRankComparison_lift :
    spQMap (qFunctor.map (nablaFunctor.map (originalMayStrictEvenLeg p))) ≫
      evenPicardLift p (strictEvenRankPicard p) (strictEvenRankHalfRank p) pullback.condition =
      originalMayEvenPicardLift p (originalMayStrictLaws p) := by
  have picardMap :
      spQMap (qFunctor.map (nablaFunctor.map (originalMayStrictEvenLeg p))) ≫
        picardSquareMap p (strictEvenRankGamma p) (strictEvenRankPicard p) =
      picardSquareMap p (sphereMayOperatorBarGamma p)
        (sphereMayOperatorBarToPicard p (originalMayStrictLaws p)) := by
    change qFunctor.map (nablaFunctor.map (originalMayStrictEvenLeg p)) ≫
      qFunctor.map (nablaFunctor.map (strictEvenRankPicard p)) = _
    rw [← Functor.map_comp, ← Functor.map_comp, originalMayStrictEvenLeg_picard]
  have rankMap :
      spQMap (qFunctor.map (nablaFunctor.map (originalMayStrictEvenLeg p))) ≫
        rankSquareMap (strictEvenRankGamma p) (strictEvenRankHalfRank p) =
      rankSquareMap (sphereMayOperatorBarGamma p)
        (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)) := by
    change qFunctor.map (nablaFunctor.map (originalMayStrictEvenLeg p)) ≫
      qFunctor.map (nablaFunctor.map (strictEvenRankHalfRank p)) = _
    rw [← Functor.map_comp, ← Functor.map_comp, originalMayStrictEvenLeg_halfRank]
  unfold originalMayEvenPicardLift evenPicardLift
  apply pullback.hom_ext
  · rw [Category.assoc, comparison_fst, comparison_fst]
    exact picardMap
  · rw [Category.assoc, comparison_snd, comparison_snd, ← Category.assoc, rankMap]

/-- The strict Γ-space factorization recovers the retained spectrum map,
through the specified comparison and the specified replacement unit. -/
theorem originalMayStrictEvenLeg_comparison :
    GammaSpace.nablaMap (originalMayStrictEvenLeg p) ≫ strictEvenRankComparison p =
      rectifiedMayToEvenPicard p := by
  rw [rectifiedMayToEvenPicard_evenLift]
  let m := nablaFunctor.map (originalMayStrictEvenLeg p)
  let lift : (qFunctor.obj (strictEvenRankGamma p).nabla) ⟶ (evenPicard p : Spectrum.{1}) :=
    evenPicardLift p (strictEvenRankPicard p) (strictEvenRankHalfRank p) pullback.condition
  have liftEq : qFunctor.map m ≫ lift =
      (originalMayEvenPicardLift p (originalMayStrictLaws p) :
        _ ⟶ (evenPicard p : Spectrum.{1})) := strictEvenRankComparison_lift p
  exact (Category.assoc m (qUnitNat.app _) lift).symm.trans
    ((congrArg (· ≫ lift) (qUnitNat.naturality m)).trans
      ((Category.assoc (qUnitNat.app _) (qFunctor.map m) lift).trans
        (congrArg (qUnitNat.app _ ≫ ·) liftEq)))

end StableAdams.EvenPicardSpectrum.MayRectification

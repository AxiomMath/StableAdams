module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneVertex
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.StableEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.EvenRankTarget
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.RankCriterion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.ComponentRank
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedSpecial
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Components
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.McDuffSegalGroupCompletion StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev hA := sphereMayOperatorBarGamma_isSpecial p
private abbrev hB := strictEvenRankGamma_isSpecial p
private abbrev φ := originalMayStrictEvenLeg p

/-- The actual strict May-to-even map group-completes unary components. -/
theorem originalMayStrictEvenLeg_componentGroupCompletion :
    Pi0GroupCompletion (hA p) (hB p) (φ p) := by
  let intRank := (strictEvenRankComponentEquiv p).trans MulEquiv.ulift
  refine pi0GroupCompletion_of_rank (hA p) (hB p) (φ p)
    (originalMayAugmentationRankEquiv p (hA p)) intRank ?_
  intro a
  let rank : (rankGammaTarget.level 1).π₀ → ℤ :=
    fun c => Multiplicative.toAdd (GrouplikeOmegaSpectrum.hmEval RankGroup c).down
  let unary := evalU (FinPt.of 1)
  let a' : (unary.obj (sphereMayOperatorBarGamma p)).π₀ := a
  have square :
      SSet.mapπ₀ (unary.map (strictEvenRankHalfRank p))
        (SSet.mapπ₀ (unary.map (φ p)) a') =
      SSet.mapπ₀ (unary.map (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p))) a' := by
    rw [← SSet.mapπ₀_comp_apply, ← Functor.map_comp, originalMayStrictEvenLeg_halfRank]
  exact (congrArg rank square).trans (sphereMayOperatorBarHalfRank_component_triangle p (hA p) a)

/-- Recognition on the actual strict even representative with the translating
vertex fixed by the literal rank-one identity. -/
theorem originalMayStrictEvenLeg_nabla_stable_of_translation
    (surj : translationSurjective (hB p) (φ p) (originalMayRankOneVertex p))
    (inj : translationInjective (hA p) (φ p) (originalMayRankOneVertex p)) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap (φ p)) :=
  nabla_stable_of_translation (hA p) (hB p) (φ p) (originalMayRankOneVertex p)
    (strictEvenRankGamma_grouplike p) (originalMayStrictEvenLeg_componentGroupCompletion p)
    surj inj

/-- Recognition transports to the retained even spectrum along the comparison
with the strict rank model. -/
theorem rectifiedMayToEvenPicard_weak_of_strictEven_translation
    (surj : translationSurjective (hB p) (φ p) (originalMayRankOneVertex p))
    (inj : translationInjective (hA p) (φ p) (originalMayRankOneVertex p)) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  (rectifiedMayToEvenPicard_weak_iff_strictEvenLeg p).2
    (originalMayStrictEvenLeg_nabla_stable_of_translation p surj inj)

end StableAdams.EvenPicardSpectrum.MayRectification

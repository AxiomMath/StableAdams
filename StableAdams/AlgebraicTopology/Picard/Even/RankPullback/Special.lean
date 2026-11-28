module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.EvenRankTarget
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseFibrant
import StableAdams.AlgebraicTopology.GammaSpace.PathCone.OrderedComplexSpecial
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.ArithmeticFractureSquare.RigidReedyU

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] bfModel

private theorem rankGammaTarget_isDisc (S : FinPt) : IsDisc (rankGammaTarget.obj.obj S) :=
  fun _ => inferInstanceAs (IsIso (𝟙 _))

/-- Doubling is a BF fibration since all the relative matching maps
are maps between discrete simplicial sets. -/
theorem doubleGamma_bfFib : BFFib doubleGamma := by
  intro n
  rw [PointedSimplicialSetModel.PointedModel.fibP_iff]
  refine rlp_of_isDisc (isDisc_comp (rankGammaTarget_isDisc _) _) (isDisc_comp ?_ _) _
  refine isDisc_of_isLimit (limit.isLimit _) fun j => ?_
  rcases j with _ | _ | _
  · exact isDisc_matchObj n _ rankGammaTarget_isDisc
  · exact rankGammaTarget_isDisc _
  · exact isDisc_matchObj n _ rankGammaTarget_isDisc

/-- The strict rank-pullback Γ-space is special in the retained BF model. -/
theorem strictEvenRankGamma_isSpecial (p : ℕ) [Fact p.Prime] :
    (strictEvenRankGamma p).IsSpecial := by
  have : Fibration doubleGamma := (fibration_iff _).2 doubleGamma_bfFib
  exact SpecialOrderedComplexCone.isSpecial_of_isPullback (IsPullback.of_hasPullback (rankGamma p) doubleGamma)
    (picardSpecial p) (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup) (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup)

end StableAdams.EvenPicardSpectrum.MayRectification

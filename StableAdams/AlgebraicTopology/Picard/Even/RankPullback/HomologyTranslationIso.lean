module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslation
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Grouplike
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion
open scoped Simplicial

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (v : (strictEvenRankUnary p) _⦋0⦌)
  (hv : strictEvenRankUnaryGrade p _ v = 1) (k : ULift.{1} ℤ) (n : ℕ)

/-- The grouplike target translation is invertible on every successive
half-rank summand. -/
theorem strictEvenRankTranslation_isIso :
    IsIso (strictEvenRankTranslation p v hv k n) := by
  let hB := strictEvenRankGamma_isSpecial p
  let f := actH (ULift.{1} ℤ) (strictEvenRankGamma p) hB v n
  have : IsIso f :=
    actH_isIso (ULift.{1} ℤ) (strictEvenRankGamma p) hB v n (strictEvenRankGamma_grouplike p)
  let h := strictEvenRankUnaryHomology_isColimit p n
  let successor := Equiv.addRight (1 : ULift.{1} ℤ)
  have successorCofan : IsColimit
      (Cofan.mk ((strictEvenRankUnary p).homology liftedIntegerCoefficient n)
        (fun i => SSet.homologyMap (strictEvenRankUnaryFiberInclusion p (i + 1))
          liftedIntegerCoefficient n)) :=
    (Cofan.isColimitEquivOfEquiv successor _) h
  exact isIso_of_cofan_summand h successorCofan f
    (fun i => strictEvenRankTranslation p v hv i n)
    (fun i => strictEvenRankTranslation_square p v hv i n) k

end StableAdams.EvenPicardSpectrum.MayRectification

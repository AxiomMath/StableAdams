module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizedComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.FiniteRankCriterion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeOneStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]
private abbrev D := mayZeroSectionGammaGradeSeq (singularLocalTwoSphere p) ⋙
  SSet.homologyFunctor liftedIntegerCoefficient 1

theorem originalMayPositiveGradeHOne_colimit_isIso (m : ℕ) :
    IsIso (colimit.ι (D p) (m+1)) := by
  apply originalMayGrade_colimit_isIso_of_step
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact originalMayLiteralPositiveGradeHOne_stabilize_isIso p k

theorem originalMayStabilizedGradeHomology_one_bijective_iff_positiveRank (m : ℕ) :
    Function.Bijective (originalMayStabilizedGradeHomology p 1) ↔
      IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p (m+1)) liftedIntegerCoefficient 1) := by
  have := originalMayPositiveGradeHOne_colimit_isIso p m
  exact originalMayStabilizedGradeHomology_bijective_iff_of_colimit_isIso p 1 (m+1)

end StableAdams.EvenPicardSpectrum.MayRectification

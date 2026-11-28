module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizedComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.FiniteRankCriterion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.BarStabilizationCriterion
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.StableRange
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev D (q : ℕ) := mayZeroSectionGammaGradeSeq (singularLocalTwoSphere p) ⋙
  SSet.homologyFunctor liftedIntegerCoefficient q

theorem originalMayPositiveGradeHomology_colimit_isIso_in_range (m q : ℕ)
    (hr : q+2 ≤ 2*(m+1)) : IsIso (colimit.ι (D p q) (m+1)) :=
  originalMayPositiveGradeHomology_colimit_isIso_of_positiveBarSteps p m q fun n hn j hj =>
    originalMayPositiveBarPiStep_bijective_in_range p n j (by omega)

theorem originalMayStabilizedGradeHomology_bijective_iff_in_range (m q : ℕ)
    (hr : q+2 ≤ 2*(m+1)) :
    Function.Bijective (originalMayStabilizedGradeHomology p q) ↔
      IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p (m+1)) liftedIntegerCoefficient q) := by
  have := originalMayPositiveGradeHomology_colimit_isIso_in_range p m q hr
  exact originalMayStabilizedGradeHomology_bijective_iff_of_colimit_isIso p q (m+1)

end StableAdams.EvenPicardSpectrum.MayRectification

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceHomotopyGroups
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.DegreeOne
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StableRange
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StableEquivalenceCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]

/-- At rank m+1, integral homology in degree q+1 only needs the first q+1
higher label groups together with the comparison on units. -/
theorem originalMayFiniteLabelTests_homology (m q : ℕ)
    (units : Function.Bijective (originalMayCoreLoopOfUnit p m))
    (higher : ∀ j ≤ q, Function.Bijective (originalMayCoreHomotopyOfLabel p (m+1) j)) :
    IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p (m+1)) liftedIntegerCoefficient (q+1)) := by
  let x := RestrictedEndRoofComparison.rz (selfEqRankBarSubdivisionInclude p (m+1)) (selfEqRankBarSubdivisionMark p (m+1))
  have h (i : ℕ) (hi : i ≤ q+1) : Function.Bijective (originalMaySubdivisionStageHomotopyMap p (m+1) i x) := by
    apply (selfEqRankBarCoreHomotopyMap_bijective_iff p (m+1) i).mp
    cases i with
    | zero => exact (originalMayCoreLoopOfUnit_bijective_iff p m).mp units
    | succ j => exact (originalMayCoreHomotopyOfLabel_bijective_iff p (m+1) j).mp (higher j (by omega))
  exact originalMaySubdivisionCoreStage_range p (m+1) (q+1) x (fun i hi => h i hi.le) (h _ le_rfl).surjective

/-- In H₁ a single rank-one unit test suffices. In H_{q+2} only one positive
rank and finitely many higher label comparisons at that rank are required. -/
theorem rectifiedMayToEvenPicard_weak_of_finiteLabelTests
    (one : Function.Bijective (originalMayCoreLoopOfUnit p 0))
    (units : ∀ q : ℕ, Function.Bijective (originalMayCoreLoopOfUnit p ((q+3)/2)))
    (higher : ∀ q : ℕ, ∀ j ≤ q+1, Function.Bijective (originalMayCoreHomotopyOfLabel p ((q+3)/2+1) j)) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) := by
  apply rectifiedMayToEvenPicard_weak_of_positiveGradeHomology
  intro q
  cases q with
  | zero => exact originalMayStabilizedGradeHomology_one_bijective_of_coreLoopOfUnit p 0 one
  | succ n =>
    apply (originalMayStabilizedGradeHomology_bijective_iff_in_range p ((n+3)/2) (n+2) (by omega)).2
    exact originalMayFiniteLabelTests_homology p _ (n+1) (units n) (higher n)

end StableAdams.EvenPicardSpectrum.MayRectification

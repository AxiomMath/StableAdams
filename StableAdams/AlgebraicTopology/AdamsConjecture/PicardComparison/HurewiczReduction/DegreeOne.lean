module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceHomotopyGroups
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizedComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeZero
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.DegreeOneNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeOneCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]

private theorem connected_real {K : SSet.{1}} (x : SSet.toTop.obj K) (h : Subsingleton K.π₀) :
    PathConnectedSpace (SSet.toTop.obj K) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨⟨ZerothHomotopy.mk x⟩, (piZeroRealizationEquiv _).injective.subsingleton⟩

theorem originalMayStabilizedGradeHomology_one_bijective_of_coreLoopOfUnit (m : ℕ)
    (h : Function.Bijective (originalMayCoreLoopOfUnit p m)) :
    Function.Bijective (originalMayStabilizedGradeHomology p 1) := by
  let k := m+1
  let S := nativeMaySubdivisionGrade p k
  let T := originalPicardCoreDegreeFiber p (2*(k : ℤ))
  let f := originalMaySubdivisionCoreStage p k
  let x := RestrictedEndRoofComparison.rz (selfEqRankBarSubdivisionInclude p k) (selfEqRankBarSubdivisionMark p k)
  have hπ := (selfEqRankBarCoreHomotopyMap_bijective_iff p k 0).mp
    ((originalMayCoreLoopOfUnit_bijective_iff p m).mp h)
  have hs := originalMayUnaryFiber_components_subsingleton p k
  have hcS := connected_real x (nativeMaySubdivisionGradeInclude_weak p k).bijective_mapπ₀.injective.subsingleton
  have hcT := connected_real ((SSet.toTop.map f).hom x) (originalPicardCoreDegreeFiber_connected p (2*(k : ℤ))).1
  apply (originalMayStabilizedGradeHomology_one_bijective_iff_positiveRank p m).mpr
  apply (originalMaySubdivisionCoreStage_homology_isIso_iff p k 1).mp
  exact lifted_simplicial_homologyOne_isIso_of_piOne f x
    (bijective_basedHomotopyGroupMap _ rfl hπ)

end StableAdams.EvenPicardSpectrum.MayRectification

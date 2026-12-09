module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.Inclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.LiftHomologyRange
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeZero
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion StableAdams.SectionedFibrationClassification.CBar
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev chart := mayZeroSectionGammaRankMonoidBarIso (X p) k
private abbrev step := (selfEqRankMonoidBarTensor (X p) k).singNerveMap
private abbrev B := (selfEqRankMonoidAction (X p) k).actionCat.singNerve
private abbrev C := liftedIntegerCoefficient

private theorem components : Subsingleton (B p k).π₀ := by
  have h := originalMayUnaryFiber_components_subsingleton p k
  have h' : Subsingleton (mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade k)).π₀ :=
    (originalMayGradeAugmentation_weak p k).bijective_mapπ₀.surjective.subsingleton
  exact (SSetW.isWeakEquivalence_of_isIso (chart p k).hom).bijective_mapπ₀.injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
theorem originalMayLiteralGradeHomology_isIso_of_barRange (q : ℕ) (x : SSet.toTop.obj (B p k))
    (lower : ∀ i < q, Function.Bijective (homotopyGroupMap (Fin (i+1)) (RestrictedEndRoofComparison.rz (step p k)) x))
    (top : Function.Surjective (homotopyGroupMap (Fin (q+1)) (RestrictedEndRoofComparison.rz (step p k)) x)) :
    IsIso (SSet.homologyMap (mayZeroSectionGammaGradeTensorMap (X p) k) C q) := by
  have := components p k
  have := components p (k+1)
  have h := homology_iso_of_realized_based_range (step p k) q x lower top
  let F : SSet.{1} ⥤ ModuleCat.{1} (ULift.{1} ℤ) := SSet.homologyFunctor C q
  let e := F.mapIso (chart p k)
  let e' := F.mapIso (chart p (k+1))
  have sq : e.hom ≫ F.map (mayZeroSectionGammaGradeTensorMap (X p) k) = F.map (step p k) ≫ e'.hom := by
    exact ((F.map_comp _ _).symm.trans
      ((congrArg F.map (mayZeroSectionGammaRankMonoidBarIso_natural (X p) k).symm).trans (F.map_comp _ _)))
  have ha : IsIso (F.map (step p k)) := h
  have : IsIso e.hom := e.isIso_hom
  have : IsIso e'.hom := e'.isIso_hom
  change IsIso (F.map (mayZeroSectionGammaGradeTensorMap (X p) k))
  exact IsIso.of_isIso_fac_left sq

end StableAdams.EvenPicardSpectrum.MayRectification

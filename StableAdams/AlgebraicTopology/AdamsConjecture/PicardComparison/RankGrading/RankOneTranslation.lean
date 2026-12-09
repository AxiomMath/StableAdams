module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.StableEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.TensorByObject
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneVertex
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslationIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.McDuffSegalGroupCompletion

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.EvenPicardSpectrum

/-- The literal translating vertex is the singleton object of rank one. -/
theorem mayZeroSectionGammaRankOneVertex_rank (X : SmashPow.PtSSet.{1}) :
    mayZeroSectionGammaComponentRank X (SSet.π₀.mk (mayZeroSectionGammaRankOneVertex X)) = 1 := by
  let D := selfEqDiscreteFixedSmash X
  let a := D.obEquiv.symm ⟨1, PUnit.unit⟩
  let e := PtSSet.toSSet.mapIso ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso
    (mayZeroSectionLabelIso X))
  have label :
      e.hom.app (op ⦋0⦌) (mayZeroSectionGammaRankOneVertex X) = mayTensorVertex D.toKPermCat a := by
    change (e.inv ≫ e.hom).app (op ⦋0⦌) (mayTensorVertex D.toKPermCat a) = _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  exact (mayZeroSectionGammaComponentRank_object X _ a label).trans
    (congrArg Sigma.fst (D.obEquiv.apply_symm_apply ⟨1, PUnit.unit⟩))

namespace MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev φ := originalMayStrictEvenLeg p
private abbrev v := originalMayRankOneVertex p

/-- The chosen translating vertex in the retained May source has natural grade one. -/
theorem originalMayRankOneVertex_grade :
    originalMayUnaryGrade p (op ⦋0⦌) (v p) = 1 := by
  change mayZeroSectionGammaComponentRank (singularLocalTwoSphere p)
    (SSet.π₀.mk ((originalMayUnaryAugmentation p).app (op ⦋0⦌) (v p))) = 1
  exact (congrArg (fun x => mayZeroSectionGammaComponentRank (singularLocalTwoSphere p) (SSet.π₀.mk x))
    (originalMayRankOneVertex_aug p)).trans (mayZeroSectionGammaRankOneVertex_rank _)

/-- The strict even leg takes the actual translating vertex to half-rank one. -/
theorem originalMayStrictEvenRankOne_image_grade :
    strictEvenRankUnaryGrade p (op ⦋0⦌) (imageVertex (φ p) (v p)) = 1 := by
  change strictEvenRankUnaryGrade p (op ⦋0⦌)
    ((originalMayStrictEvenUnary p).app (op ⦋0⦌) (v p)) = 1
  rw [originalMayStrictEvenUnary_grade, originalMayRankOneVertex_grade]
  apply ULift.ext
  rfl

variable (k : ULift.{1} ℤ) (n : ℕ)

/-- Translation between the actual successor fibres, at the image of the
chosen May rank-one vertex. -/
abbrev originalMayEvenTargetTranslation :=
  strictEvenRankTranslation p (imageVertex (φ p) (v p))
    (originalMayStrictEvenRankOne_image_grade p) k n

theorem originalMayEvenTargetTranslation_square :
    SSet.homologyMap (strictEvenRankUnaryFiberInclusion p k) liftedIntegerCoefficient n ≫
      actH (ULift.{1} ℤ) (strictEvenRankGamma p) (strictEvenRankGamma_isSpecial p)
        (imageVertex (φ p) (v p)) n =
    originalMayEvenTargetTranslation p k n ≫
      SSet.homologyMap (strictEvenRankUnaryFiberInclusion p (k + 1)) liftedIntegerCoefficient n :=
  strictEvenRankTranslation_square p _ (originalMayStrictEvenRankOne_image_grade p) k n

theorem originalMayEvenTargetTranslation_isIso : IsIso (originalMayEvenTargetTranslation p k n) :=
  strictEvenRankTranslation_isIso p _ (originalMayStrictEvenRankOne_image_grade p) k n

end MayRectification
end StableAdams.EvenPicardSpectrum

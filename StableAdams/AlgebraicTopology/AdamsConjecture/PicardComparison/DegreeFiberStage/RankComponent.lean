module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.Lift
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.Grade
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.Augmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.PicardMapFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion SSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p
private abbrev one := FinPt.of 1
private abbrev core :=
  InvertibleFiberCore.invertibleCore (presentation p) (monoidalPresentation p)

def originalPicardRetainedToCore :
    (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).toSSet ⟶ core p :=
  (ComponentSegal.fibreIso (picardCoreProjection p) 1).inv ≫
    (InvertibleFiberCore.unitFibreIso (presentation p) (monoidalPresentation p)).hom

set_option backward.isDefEq.respectTransparency false in
omit [Fact p.Prime] in
theorem originalPicardRetainedToCore_toUnary :
    originalPicardRetainedToCore p ≫ originalPicardCoreToUnary p = gammaFibreInclude (picardCoreProjection p) 1 := by
  unfold originalPicardRetainedToCore originalPicardCoreToUnary PicardSpecial.fibreIncl gammaFibreInclude
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (ComponentSegal.fibreIso (picardCoreProjection p) 1).inv_hom_id_assoc
    (gammaFibreInclude (picardCoreProjection p) 1)

/-- The right-leg image of every subdivided May label in the original
localized Picard core, before taking the rank fibre. -/
def originalMaySubdivisionToCore : nativeMayLabelSubdivision (X p) 1 ⟶ core p :=
  nativeMaySubdivisionFibre (X p) 1 ≫
    originalMayRightFibreFamily p (originalMayStrictLaws p) 1 ≫ originalPicardRetainedToCore p

theorem originalMaySubdivisionToCore_toUnary :
    originalMaySubdivisionToCore p ≫ originalPicardCoreToUnary p =
      nativeMaySubdivisionInclude (X p) 1 ≫ (evalU one).map
        (sphereMayOperatorBarToPicard p (originalMayStrictLaws p)) := by
  let c := nativeMaySubdivisionFibre (X p) 1
  let g := originalMayRightFibreFamily p (originalMayStrictLaws p) 1
  let u := originalPicardCoreToUnary p
  let r := originalPicardRetainedToCore p
  let source := gammaFibreInclude (mayOperatorBarFirstProjection (X p)) 1
  let φ := (evalU one).map (sphereMayOperatorBarToPicard p (originalMayStrictLaws p))
  change (c ≫ g ≫ r) ≫ u = (c ≫ source) ≫ φ
  rw [Category.assoc c, Category.assoc g, originalPicardRetainedToCore_toUnary, Category.assoc c]
  exact congrArg (c ≫ ·) (originalMayRightLeg_fibreFamily p (originalMayStrictLaws p) 1).symm

variable (k : ℕ)

private abbrev degree : ℤ := 2 * (k : ℤ)

private def gradeInclusion : nativeMaySubdivisionGrade p k ⟶ nativeMayLabelSubdivision (X p) 1 :=
  Subcomplex.ι _

theorem originalMaySubdivisionGradeToCore_square :
    (gradeInclusion p k ≫ originalMaySubdivisionToCore p) ≫ originalPicardCoreToUnary p =
      nativeMaySubdivisionGradeInclude p k ≫ originalMayAmbientDegreeFiberMap p k ≫
        ambientPicardUnaryDegreeFiberInclusion p (degree k) := by
  rw [Category.assoc, originalMaySubdivisionToCore_toUnary, originalMayAmbientDegreeFiberMap_inclusion]
  rfl

/-- The actual rank-`k` subdivided label map into the degree-`2k`
original localized Picard core. -/
def originalMaySubdivisionCoreStage :
    nativeMaySubdivisionGrade p k ⟶ originalPicardCoreDegreeFiber p (degree k) :=
  originalMayCoreStageLift p k (nativeMaySubdivisionGradeInclude p k)
    (gradeInclusion p k ≫ originalMaySubdivisionToCore p)
    (originalMaySubdivisionGradeToCore_square p k)

@[reassoc]
theorem originalMaySubdivisionCoreStage_toCore :
    originalMaySubdivisionCoreStage p k ≫ originalPicardCoreDegreeFiberInclusion p (degree k) =
      gradeInclusion p k ≫ originalMaySubdivisionToCore p :=
  originalMayCoreStageLift_toCore p k _ _ _

@[reassoc]
theorem originalMaySubdivisionCoreStage_toAmbient :
    originalMaySubdivisionCoreStage p k ≫ originalPicardCoreDegreeFiberToAmbient p (degree k) =
      nativeMaySubdivisionGradeInclude p k ≫ originalMayAmbientDegreeFiberMap p k :=
  originalMayCoreStageLift_toAmbient p k _ _ _

theorem originalMaySubdivisionCoreStage_homology_isIso_iff (n : ℕ) :
    IsIso (SSet.homologyMap (originalMaySubdivisionCoreStage p k)
        liftedIntegerCoefficient n) ↔
      IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient n) :=
  originalMayCoreStageLift_homology_isIso_iff p k _ _ _ (nativeMaySubdivisionGradeInclude_weak p k) n

end StableAdams.EvenPicardSpectrum.MayRectification

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeSequence
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslationSequence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneTranslation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizationMap
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiberHomology
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (q : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev C := liftedIntegerCoefficient
private abbrev φ := originalMayStrictEvenLeg p
private abbrev v := originalMayRankOneVertex p

/-- The nonnegative target sequence translated by the image of the actual rank-one object. -/
abbrev originalMayEvenTargetSeq :=
  strictEvenRankTranslationSeq p (imageVertex (φ p) (v p)) (originalMayStrictEvenRankOne_image_grade p) q

private theorem innerSquare {V : Type*} [Category* V] {A₀ A₁ B₀ B₁ A B : V}
    {s : A₀ ⟶ A₁} {t : B₀ ⟶ B₁} {f : A₀ ⟶ B₀} {g : A₁ ⟶ B₁}
    {i : A₀ ⟶ A} {j : A₁ ⟶ A} {h : B₀ ⟶ B} {k : B₁ ⟶ B} [Mono k]
    {a : A ⟶ A} {b : B ⟶ B} {u : A ⟶ B}
    (ha : i ≫ a = s ≫ j) (hb : h ≫ b = t ≫ k)
    (hf : i ≫ u = f ≫ h) (hg : j ≫ u = g ≫ k) (hu : a ≫ u = u ≫ b) :
    s ≫ g = f ≫ t := by
  apply (cancel_mono k).mp
  simp only [Category.assoc, ← hg, ← hb]
  rw [← Category.assoc, ← ha, Category.assoc, hu, ← Category.assoc, hf, Category.assoc]

theorem originalMayGradeHomologyStep_fibreSquare (k : ℕ) :
    originalMayGradeHomologyStep p k q ≫ SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p (k+1)) C q =
      SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) C q ≫
        originalMayEvenTargetTranslation p (ULift.up (k : ℤ)) q := by
  let j := SSet.homologyMap (strictEvenRankUnaryFiberInclusion p (ULift.up ((k+1 : ℕ) : ℤ))) C q
  have : Mono j := by
    unfold j
    rw [← strictEvenRankUnaryHomology_ι]
    infer_instance
  exact innerSquare (k := j) (originalMayGradeHomologyStep_inclusion p k q)
    (originalMayEvenTargetTranslation_square p _ q)
    (originalMayStrictEvenUnaryHomology_square p q k) (originalMayStrictEvenUnaryHomology_square p q (k+1))
    (actH_natural (ULift.{1} ℤ) (sphereMayOperatorBarGamma_isSpecial p) (strictEvenRankGamma_isSpecial p)
      (φ p) (v p) q)

set_option backward.isDefEq.respectTransparency false in
/-- The actual May strict even map on all literal grades. -/
def originalMayLiteralGradeComparison :
    mayZeroSectionGammaGradeSeq (X p) ⋙ SSet.homologyFunctor C q ⟶ originalMayEvenTargetSeq p q :=
  NatTrans.ofSequence (fun k => (originalMayGradeHomologyIso p k q).inv ≫
    SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) C q) fun k => by
    simp only [Functor.comp_map, mayZeroSectionGammaGradeSeq, originalMayEvenTargetSeq,
      strictEvenRankTranslationSeq, Functor.ofSequence_map_homOfLE_succ]
    apply (cancel_epi (originalMayGradeHomologyIso p k q).hom).mp
    simpa only [originalMayGradeHomologyStep, Category.assoc, Iso.hom_inv_id_assoc, SSet.homologyFunctor_map, originalMayEvenTargetTranslation] using
      originalMayGradeHomologyStep_fibreSquare p q k

theorem originalMayLiteralGradeComparison_app (k : ℕ) :
    (originalMayLiteralGradeComparison p q).app k = (originalMayGradeHomologyIso p k q).inv ≫
      SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) C q := rfl

end StableAdams.EvenPicardSpectrum.MayRectification

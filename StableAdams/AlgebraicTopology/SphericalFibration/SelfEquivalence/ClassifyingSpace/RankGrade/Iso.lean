module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})
private abbrev D := selfEqDiscreteFixedSmash X
private abbrev C := (D X).toKPermCat.toKArrowCat
private abbrev inc := selfEqRankMonoidInclusion X
private abbrev ret := selfEqRankMonoidRetraction X

private theorem fixedOb (k : ℕ) (a : (C X).Ob) (h : (D X).grade a = k) :
    (inc X k).obMap ((ret X k).obMap a) = a := by
  rcases a with ⟨i, x⟩
  change i = k at h
  subst i
  cases x
  rfl

private theorem fixedMor (k : ℕ) (f : (C X).Mor) (h : (D X).grade ((C X).src f) = k) :
    (inc X k).morMap ((ret X k).morMap f) = f := by
  rcases f with ⟨i, y⟩
  change i = k at h
  subst i
  exact congrArg (inc X k).morMap (congrArg (fun g => g.morMap y)
    (selfEqRankMonoidInclusion_retraction X k))

private theorem fixedLevel (k n : ℕ) (F : (C X).Level n) (h : ∀ j, (D X).grade (F.obj j) = k) :
    (inc X k).levelMap n ((ret X k).levelMap n F) = F := by
  apply (C X).coords_injective n
  apply Prod.ext
  · exact funext fun j => fixedOb X k (F.obj j) (h j)
  · funext j
    let a := (F.map' j (j+1) : _ ⟶ _)
    apply fixedMor X k (a : ArrowCat.Hom _ _ _).val
    exact (congrArg (D X).grade (a : ArrowCat.Hom _ _ _).src_eq).trans (h _)

private theorem fixedSimplex (k : ℕ) {K : SimplexCategoryᵒᵖ}
    (s : (selfEqUnaryGrade X k).toSSet.obj K) :
    (inc X k).singNerveMap.app K ((ret X k).singNerveMap.app K s.val) = s.val := by
  apply (TopCat.toSSetObjEquivSet ((C X).internalNerve.obj K) K).injective
  refine ContinuousMap.ext fun w => fixedLevel X k _ (gsxAt s.val w) (fun j => ?_)
  exact (gRank_simplex (C := C X) (ρ := (D X).grade)
    ((continuous_sigma_iff.2 fun _ => continuous_const :
      Continuous (Sigma.fst : (Σ i, (D X).V i) → ℕ)).comp (D X).obEquiv.continuous)
    (grade_src_eq_tgt (D X)) s.val w j).trans s.property

/-- The grade fibre is the classifying singular nerve of its actual self-equivalence monoid. -/
def selfEqRankMonoidGradeIso (k : ℕ) :
    (selfEqRankMonoidAction X k).actionCat.singNerve ≅ (selfEqUnaryGrade X k).toSSet where
  hom := selfEqRankMonoidToGrade X k
  inv := (selfEqUnaryGrade X k).ι ≫ (ret X k).singNerveMap
  hom_inv_id := by
    change (inc X k).singNerveMap ≫ (ret X k).singNerveMap = _
    rw [← KArrowFunctor.singNerveMap_comp, selfEqRankMonoidInclusion_retraction,
      KArrowFunctor.singNerveMap_id]
  inv_hom_id := by
    ext K s
    exact Subtype.ext (fixedSimplex X k s)

end StableAdams.EvenPicardSpectrum

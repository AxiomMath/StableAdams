module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IntervalQuotient
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IntervalQuotientDesc
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PointedCircleIntervalQuotient
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

def pointedIntervalPair : (𝟙_ PointedSSet.{0}) ⨿ (𝟙_ PointedSSet.{0}) ⟶ Iplus :=
  coprod.desc (endpt 0) (endpt 1)

theorem pointedIntervalPair_condition :
    pointedIntervalPair ≫ intervalCircleQuotient =
      pointedToZero _ ≫ pointedFromZero PointedSSet.circle := by
  apply coprod.hom_ext
  · rw [show (coprod.inl : (𝟙_ PointedSSet.{0}) ⟶ _) ≫
      (pointedIntervalPair ≫ intervalCircleQuotient) = endpt 0 ≫
      intervalCircleQuotient from coprod.inl_desc_assoc _ _ _]
    rw [intervalCircleQuotient_endpoint, ← Category.assoc]
    congr 1
  · rw [show (coprod.inr : (𝟙_ PointedSSet.{0}) ⟶ _) ≫
      (pointedIntervalPair ≫ intervalCircleQuotient) = endpt 1 ≫
      intervalCircleQuotient from coprod.inr_desc_assoc _ _ _]
    rw [intervalCircleQuotient_endpoint, ← Category.assoc]
    congr 1

theorem pointedCircleCocone_left
    (s : PushoutCocone pointedIntervalPair (pointedToZero _)) :
    endpt 0 ≫ s.inl = pointedToZero _ ≫ pointedFromZero s.pt := by
  have h := congrArg (fun a => (coprod.inl : (𝟙_ PointedSSet.{0}) ⟶ _) ≫ a) s.condition
  exact ((coprod.inl_desc_assoc (endpt 0) (endpt 1) s.inl).symm.trans h).trans (by rw [← Category.assoc,
    pointedZero_isZero.eq_of_tgt (coprod.inl ≫ pointedToZero _) (pointedToZero _),
    pointedZero_isZero.eq_of_src s.inr (pointedFromZero s.pt)])

theorem pointedCircleCocone_right
    (s : PushoutCocone pointedIntervalPair (pointedToZero _)) :
    endpt 1 ≫ s.inl = pointedToZero _ ≫ pointedFromZero s.pt := by
  have h := congrArg (fun a => (coprod.inr : (𝟙_ PointedSSet.{0}) ⟶ _) ≫ a) s.condition
  exact ((coprod.inr_desc_assoc (endpt 0) (endpt 1) s.inl).symm.trans h).trans (by rw [← Category.assoc,
    pointedZero_isZero.eq_of_tgt (coprod.inr ≫ pointedToZero _) (pointedToZero _),
    pointedZero_isZero.eq_of_src s.inr (pointedFromZero s.pt)])

theorem pointedCircle_isPushout :
    IsPushout pointedIntervalPair (pointedToZero _)
      intervalCircleQuotient (pointedFromZero PointedSSet.circle) where
  w := pointedIntervalPair_condition
  isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s => pointedCircleDesc s.inl (pointedCircleCocone_left s) (pointedCircleCocone_right s))
    (fun s => intervalCircleQuotient_desc s.inl _ _)
    (fun s => pointedZero_isZero.eq_of_src _ _)
    (fun s m hm _ => intervalCircleQuotient_hom_ext
      (hm.trans (intervalCircleQuotient_desc s.inl _ _).symm))⟩

end StableAdams.PointedCircleIntervalQuotient

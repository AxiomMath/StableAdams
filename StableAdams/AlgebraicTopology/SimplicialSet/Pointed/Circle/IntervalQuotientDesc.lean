module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IntervalQuotient
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IntervalEndpoint
import StableAdams.AlgebraicTopology.SimplicialSet.StdSimplexZero
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PointedCircleIntervalQuotient
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

theorem interval_endpoint_restriction {X : PointedSSet.{0}} (g : Iplus ⟶ X)
    (i : Fin 2)
    (h : endpt i ≫ g = pointedToZero _ ≫ pointedFromZero X) :
    vI i ≫ coprod.inr ≫ g.right = X.hom := by
  apply SSet.yonedaEquiv.injective
  have e := congrArg (fun a => unitVal a) h
  rw [unitVal_endpt_comp] at e
  have hz : unitVal (pointedToZero (𝟙_ PointedSSet.{0}) ≫ pointedFromZero X) =
      SSet.yonedaEquiv X.hom := by
    change X.hom.app (op ⦋0⦌) _ = X.hom.app (op ⦋0⦌) _
    congr 1
    exact Subsingleton.elim _ _
  rw [SSet.yonedaEquiv_comp, show vI i =
    SSet.const (SSet.stdSimplex.const 1 i (op ⦋0⦌)) from rfl, SSet.yonedaEquiv_const]
  exact e.trans hz

def pointedCircleDesc {X : PointedSSet.{0}} (g : Iplus ⟶ X)
    (h₀ : endpt 0 ≫ g = pointedToZero _ ≫ pointedFromZero X)
    (h₁ : endpt 1 ≫ g = pointedToZero _ ≫ pointedFromZero X) :
    PointedSSet.circle ⟶ X :=
  PointedSSet.circleDesc
    (Under.homMk (coprod.inr ≫ g.right) (by
      exact (congrArg (fun a => a ≫ coprod.inr ≫ g.right) vI_one).symm.trans
        (interval_endpoint_restriction g 1 h₁)))
    (by
      exact (congrArg (fun a => a ≫ coprod.inr ≫ g.right) vI_zero).symm.trans
        (interval_endpoint_restriction g 0 h₀))

theorem intervalCircleQuotient_desc {X : PointedSSet.{0}} (g : Iplus ⟶ X)
    (h₀ : endpt 0 ≫ g = pointedToZero _ ≫ pointedFromZero X)
    (h₁ : endpt 1 ≫ g = pointedToZero _ ≫ pointedFromZero X) :
    intervalCircleQuotient ≫ pointedCircleDesc g h₀ h₁ = g := by
  apply Under.UnderMorphism.ext
  apply coprod.hom_ext
  · simpa only [Under.comp_right, ← Category.assoc,
      show (coprod.inl : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) =
        Iplus.hom from rfl, Under.w]
  · change coprod.inr ≫ intervalCircleQuotient.right ≫
      (pointedCircleDesc g h₀ h₁).right = coprod.inr ≫ g.right
    rw [← Category.assoc, intervalCircleQuotient_inr]
    exact SSet.S1.quotient_desc _ _

theorem intervalCircleQuotient_hom_ext {X : PointedSSet.{0}}
    {f g : PointedSSet.circle ⟶ X}
    (h : intervalCircleQuotient ≫ f = intervalCircleQuotient ≫ g) : f = g := by
  apply Under.UnderMorphism.ext
  apply SSet.S1.hom_ext
  have e := congrArg (fun a => (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) ≫
    a.right) h
  simpa only [Under.comp_right, ← Category.assoc, intervalCircleQuotient_inr] using e

end StableAdams.PointedCircleIntervalQuotient

module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.RealizedComparison
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.SharpRetractive StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SingularQuotient

variable {m n : ℕ} {G : GradedGamma.{u}} (X : RigS G)
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

def actualUnionIso :
    (collapseUnion (X.sec m I) d I U : SSet.{u}) ≅ (rUnion X d I U : SSet.{u}) :=
  SSet.Subcomplex.eqToIso (rUnion_eq_sup d I U X).symm

def toActualQuotient : quotient (X.sec m I) d I U ⟶ rQuot X d I U :=
  pushout.desc (rQuotMap X d I U) (rQuotSec X d I U) (by
    change ((actualUnionIso X d I U).hom ≫ (rUnion X d I U).ι) ≫ rQuotMap X d I U =
      ((actualUnionIso X d I U).hom ≫ rUnionRetr X d I U) ≫ rQuotSec X d I U
    rw [Category.assoc, pushout.condition, ← Category.assoc])

def fromActualQuotient : rQuot X d I U ⟶ quotient (X.sec m I) d I U :=
  pushout.desc (quotientMap (X.sec m I) d I U) (quotientSection (X.sec m I) d I U) (by
    change ((actualUnionIso X d I U).inv ≫ (collapseUnion (X.sec m I) d I U).ι) ≫
        quotientMap (X.sec m I) d I U =
      ((actualUnionIso X d I U).inv ≫ unionProjection (X.sec m I) d I U) ≫
        quotientSection (X.sec m I) d I U
    rw [Category.assoc, pushout.condition, ← Category.assoc])

def actualQuotientIso : quotient (X.sec m I) d I U ≅ rQuot X d I U where
  hom := toActualQuotient X d I U
  inv := fromActualQuotient X d I U
  hom_inv_id := by
    apply pushout.hom_ext <;>
      simp only [toActualQuotient, fromActualQuotient,
        pushout.inl_desc, pushout.inl_desc_assoc, pushout.inr_desc,
        pushout.inr_desc_assoc, Category.comp_id]
  inv_hom_id := by
    apply pushout.hom_ext <;>
      simp only [toActualQuotient, fromActualQuotient,
        pushout.inl_desc, pushout.inl_desc_assoc, pushout.inr_desc,
        pushout.inr_desc_assoc, Category.comp_id]

@[reassoc (attr := simp)]
theorem quotientMap_actualIso :
    quotientMap (X.sec m I) d I U ≫ (actualQuotientIso X d I U).hom = rQuotMap X d I U :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem quotientSection_actualIso :
    quotientSection (X.sec m I) d I U ≫ (actualQuotientIso X d I U).hom = rQuotSec X d I U :=
  pushout.inr_desc _ _ _

theorem actualIso_projection :
    (actualQuotientIso X d I U).hom ≫ rQuotProj X d I U =
      quotientProjection (X.sec m I) d I U := by
  apply pushout.hom_ext
  · rw [quotientMap_actualIso_assoc, rQuotMap_proj]
    exact (quotientMap_projection (X.sec m I) d I U).symm
  · rw [quotientSection_actualIso_assoc, rQuotSec_proj]
    exact (quotientSection_projection (X.sec m I) d I U).symm

def actualTotalComparison :
    SSet.toTop.obj (quotient (singularDiagram (X.sec m I)) d I U) ⟶
      SSet.toTop.obj (rQuot X d I U) :=
  totalComparison (X.sec m I) d I U ≫ SSet.toTop.map (actualQuotientIso X d I U).hom

theorem actualTotalComparison_weak :
    IsWeakHomotopyEquivalence (actualTotalComparison X d I U).hom :=
  IsWeakHomotopyEquivalence.comp
    (SSetW.isWeakEquivalence_of_isIso (actualQuotientIso X d I U).hom)
    (totalComparison_weak (X.sec m I) d I U)

theorem actualTotalComparison_projection :
    actualTotalComparison X d I U ≫ SSet.toTop.map (rQuotProj X d I U) =
      SSet.toTop.map (quotientProjection (singularDiagram (X.sec m I)) d I U) ≫
        sSetTopAdj.counit.app (SSet.toTop.obj ((X.sec m I).obj (zeroRS m))) := by
  rw [actualTotalComparison, Category.assoc, ← SSet.toTop.map_comp,
    actualIso_projection, totalComparison_projection]

theorem actualTotalComparison_quotientMap :
    SSet.toTop.map (quotientMap (singularDiagram (X.sec m I)) d I U) ≫
        actualTotalComparison X d I U =
      sSetTopAdj.counit.app (SSet.toTop.obj ((X.sec m I).obj U)) ≫
        SSet.toTop.map (rQuotMap X d I U) := by
  rw [actualTotalComparison, ← Category.assoc, totalComparison_quotientMap,
    Category.assoc, ← SSet.toTop.map_comp, quotientMap_actualIso]

theorem actualTotalComparison_section :
    SSet.toTop.map (quotientSection (singularDiagram (X.sec m I)) d I U) ≫
        actualTotalComparison X d I U =
      sSetTopAdj.counit.app (SSet.toTop.obj ((X.sec m I).obj (zeroRS m))) ≫
        SSet.toTop.map (rQuotSec X d I U) := by
  rw [actualTotalComparison, ← Category.assoc, totalComparison_section,
    Category.assoc, ← SSet.toTop.map_comp, quotientSection_actualIso]

end StableAdams.ArithmeticFractureSquare.SingularQuotient

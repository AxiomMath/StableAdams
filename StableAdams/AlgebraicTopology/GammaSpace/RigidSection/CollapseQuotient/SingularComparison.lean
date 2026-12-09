module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Map
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SingularReplacement
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.SharpRetractive

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SingularQuotient

variable {m n : ℕ} (F : RS m ⥤ SSet.{u})

def unitDiagram : F ⟶ singularDiagram F where
  app V := sSetTopAdj.unit.app (F.obj V)
  naturality _ _ f := sSetTopAdj.unit.naturality (F.map f)

variable (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

abbrev quotientUnit : quotient F d I U ⟶ quotient (singularDiagram F) d I U :=
  quotientMapOf (unitDiagram F) U d I

theorem weak_quotientUnit : SSetW.IsWeakEquivalence (quotientUnit F d I U) :=
  weak_quotientMapOf _ _ _ _ fun V _ => KanQuillen.isWeakEquivalence_unit (F.obj V)

theorem quotientMap_unit :
    quotientMap F d I U ≫ quotientUnit F d I U =
      sSetTopAdj.unit.app (F.obj U) ≫ quotientMap (singularDiagram F) d I U :=
  quotientMap_mapOf _ _ _ _

theorem quotientSection_unit :
    quotientSection F d I U ≫ quotientUnit F d I U =
      sSetTopAdj.unit.app (F.obj (zeroRS m)) ≫ quotientSection (singularDiagram F) d I U :=
  quotientSection_mapOf _ _ _ _

theorem mem_finset_sup {E : SSet.{u}} {α : Type*} [DecidableEq α]
    (A : α → E.Subcomplex) (s : Finset α) (k) (x : E.obj k) :
    x ∈ (s.sup A).obj k ↔ ∃ c ∈ s, x ∈ (A c).obj k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    change (x ∈ (A a).obj k ∨ x ∈ (s.sup A).obj k) ↔ _
    rw [ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨c, hc, hx⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨c, Or.inr hc, hx⟩
    · rintro ⟨c, (rfl | hc), hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨c, hc, hx⟩

theorem collapse_inclusion (c : Finset (Fin (m + 1))) (hc : c ∈ collapseIdx d I U)
    (h0 : (0 : Fin (m + 1)) ∈ c) (hU : c ⊆ U.carrier) :
    F.map (incl (S := (⟨c, h0⟩ : RS m)) (T := U) hU) ≫ quotientMap F d I U =
      projection F ⟨c, h0⟩ ≫ quotientSection F d I U := by
  have hr : SSet.Subcomplex.range (F.map (incl (S := (⟨c, h0⟩ : RS m)) (T := U) hU)) ≤
      collapseUnion F d I U := by
    rw [collapseUnion, ← piece_of F U c h0 hU]
    exact Finset.le_sup hc
  let l := SSet.Subcomplex.lift (F.map (incl (S := (⟨c, h0⟩ : RS m)) (T := U) hU)) hr
  have hl : l ≫ (collapseUnion F d I U).ι =
      F.map (incl (S := (⟨c, h0⟩ : RS m)) (T := U) hU) := rfl
  calc
    _ = l ≫ (collapseUnion F d I U).ι ≫ quotientMap F d I U := by rw [← Category.assoc, hl]
    _ = l ≫ unionProjection F d I U ≫ quotientSection F d I U := by
      rw [pushout.condition]
    _ = (F.map (incl hU) ≫ projection F U) ≫ quotientSection F d I U := by
      change (l ≫ (collapseUnion F d I U).ι ≫ projection F U) ≫ _ = _
      rw [← Category.assoc, hl]
    _ = _ := by rw [inclusion_projection F U hU]

abbrev singReal : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet

theorem comparison_condition :
    (collapseUnion (singularDiagram F) d I U).ι ≫
        singReal.map (quotientMap F d I U) =
      unionProjection (singularDiagram F) d I U ≫
        singReal.map (quotientSection F d I U) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  have hx := (mem_finset_sup (piece (singularDiagram F) U) (collapseIdx d I U) k x.1).1 x.2
  obtain ⟨c, hc, hz⟩ := hx
  have hc' := mem_collapseIdx d I U hc
  rw [piece_of (singularDiagram F) U c hc'.1 hc'.2] at hz
  obtain ⟨z, hz⟩ := hz
  have e : singReal.map (F.map (incl (S := (⟨c, hc'.1⟩ : RS m)) (T := U) hc'.2)) ≫
      singReal.map (quotientMap F d I U) =
      (singReal.map (F.map (incl hc'.2)) ≫ singReal.map (projection F U)) ≫
        singReal.map (quotientSection F d I U) := by
    rw [← singReal.map_comp, collapse_inclusion F d I U c hc hc'.1 hc'.2,
      ← singReal.map_comp, inclusion_projection F U hc'.2, singReal.map_comp]
  change (singReal.map (quotientMap F d I U)).app k x.1 =
    (singReal.map (quotientSection F d I U)).app k
      ((singReal.map (projection F U)).app k x.1)
  rw [← hz]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e k) z

def quotientComparison : quotient (singularDiagram F) d I U ⟶
    singReal.obj (quotient F d I U) :=
  pushout.desc (singReal.map (quotientMap F d I U))
    (singReal.map (quotientSection F d I U)) (comparison_condition F d I U)

@[reassoc (attr := simp)]
theorem quotientMap_comparison :
    quotientMap (singularDiagram F) d I U ≫ quotientComparison F d I U =
      singReal.map (quotientMap F d I U) := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem quotientSection_comparison :
    quotientSection (singularDiagram F) d I U ≫ quotientComparison F d I U =
      singReal.map (quotientSection F d I U) := pushout.inr_desc _ _ _

theorem quotientUnit_comparison :
    quotientUnit F d I U ≫ quotientComparison F d I U =
      sSetTopAdj.unit.app (quotient F d I U) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, quotientMap_unit, Category.assoc, quotientMap_comparison]
    exact (sSetTopAdj.unit.naturality (quotientMap F d I U)).symm
  · rw [← Category.assoc, quotientSection_unit, Category.assoc, quotientSection_comparison]
    exact (sSetTopAdj.unit.naturality (quotientSection F d I U)).symm

theorem weak_quotientComparison : SSetW.IsWeakEquivalence (quotientComparison F d I U) := by
  apply SSetW.IsWeakEquivalence.of_comp_right (weak_quotientUnit F d I U)
  rw [quotientUnit_comparison]
  exact KanQuillen.isWeakEquivalence_unit _

theorem quotientComparison_projection :
    quotientComparison F d I U ≫ singReal.map (quotientProjection F d I U) =
      quotientProjection (singularDiagram F) d I U := by
  apply pushout.hom_ext
  · rw [quotientMap_comparison_assoc]
    exact ((singReal.map_comp _ _).symm.trans
      (congrArg singReal.map (quotientMap_projection F d I U))).trans
        (quotientMap_projection (singularDiagram F) d I U).symm
  · rw [quotientSection_comparison_assoc]
    exact ((singReal.map_comp _ _).symm.trans
      ((congrArg singReal.map (quotientSection_projection F d I U)).trans
        (singReal.map_id _))).trans
          (quotientSection_projection (singularDiagram F) d I U).symm

end StableAdams.ArithmeticFractureSquare.SingularQuotient

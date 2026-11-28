module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.SubcomplexUnion
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.Pushout
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.SharpRetractive

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SingularQuotient

theorem mapsTo_range {E E' Z Z' : SSet.{u}} (f : E ⟶ E')
    (i : Z ⟶ E) (i' : Z' ⟶ E') (g : Z ⟶ Z') (h : i ≫ f = g ≫ i') :
    MapsTo f (SSet.Subcomplex.range i) (SSet.Subcomplex.range i') := by
  intro k y hy
  obtain ⟨⟨x, ⟨a, rfl⟩⟩, rfl⟩ := hy
  exact ⟨g.app k a, (congrArg (fun e => e.app k a) h).symm⟩

theorem weakOn_range {E E' Z Z' : SSet.{u}} (f : E ⟶ E')
    (i : Z ⟶ E) [Mono i] (i' : Z' ⟶ E') [Mono i']
    (g : Z ⟶ Z') (h : i ≫ f = g ≫ i')
    (hw : SSetW.IsWeakEquivalence g) :
    WeakOn f (SSet.Subcomplex.range i) (SSet.Subcomplex.range i') := by
  let hm := mapsTo_range f i i' g h
  refine ⟨hm, ?_⟩
  have e : SSet.Subcomplex.toRange i ≫ rest f hm = g ≫ SSet.Subcomplex.toRange i' :=
    (cancel_mono (SSet.Subcomplex.range i').ι).1 (by
      rw [Category.assoc, rest_ι, ← Category.assoc, SSet.Subcomplex.toRange_ι,
        Category.assoc, SSet.Subcomplex.toRange_ι, h])
  have ee : rest f hm = inv (SSet.Subcomplex.toRange i) ≫ g ≫ SSet.Subcomplex.toRange i' :=
    (IsIso.eq_inv_comp _).2 e
  rw [ee]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (hw.comp (SSetW.isWeakEquivalence_of_isIso _))

theorem mapsTo_finset_sup {E E' : SSet.{u}} (f : E ⟶ E') {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → E.Subcomplex) (B : α → E'.Subcomplex)
    (h : ∀ a ∈ s, MapsTo f (A a) (B a)) :
    MapsTo f (s.sup A) (s.sup B) := by
  induction s using Finset.induction_on with
  | empty => simpa using (weakOn_bot f).1
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact mapsTo_sup (h a (Finset.mem_insert_self _ _))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

variable {m n : ℕ} {F H : RS m ⥤ SSet.{u}} (h : F ⟶ H) (U : RS m)

theorem mapsTo_piece (c : Finset (Fin (m + 1)))
    (h0 : (0 : Fin (m + 1)) ∈ c) (hc : c ⊆ U.carrier) :
    MapsTo (h.app U) (piece F U c) (piece H U c) := by
  rw [piece_of F U c h0 hc, piece_of H U c h0 hc]
  exact mapsTo_range _ _ _ (h.app ⟨c, h0⟩) (h.naturality (incl hc))

variable (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

theorem mapsTo_collapseUnion :
    MapsTo (h.app U) (collapseUnion F d I U) (collapseUnion H d I U) := by
  apply mapsTo_finset_sup
  intro c hc
  have hh := mem_collapseIdx d I U hc
  exact mapsTo_piece h U c hh.1 hh.2

def unionMap :
    (collapseUnion F d I U : SSet.{u}) ⟶ (collapseUnion H d I U : SSet.{u}) :=
  rest (h.app U) (mapsTo_collapseUnion h U d I)

@[reassoc (attr := simp)]
theorem unionMap_ι :
    unionMap h U d I ≫ (collapseUnion H d I U).ι =
      (collapseUnion F d I U).ι ≫ h.app U := rfl

theorem unionMap_projection :
    unionMap h U d I ≫ unionProjection H d I U =
      unionProjection F d I U ≫ h.app (zeroRS m) := by
  change unionMap h U d I ≫ (collapseUnion H d I U).ι ≫ projection H U =
    ((collapseUnion F d I U).ι ≫ projection F U) ≫ h.app (zeroRS m)
  rw [unionMap_ι_assoc, Category.assoc, ← h.naturality (retr (zeroRS_le m U))]

def quotientMapOf : quotient F d I U ⟶ quotient H d I U :=
  pushout.map (collapseUnion F d I U).ι (unionProjection F d I U)
    (collapseUnion H d I U).ι (unionProjection H d I U)
    (h.app U) (h.app (zeroRS m)) (unionMap h U d I)
    (unionMap_ι h U d I).symm (unionMap_projection h U d I).symm

@[reassoc (attr := simp)]
theorem quotientMap_mapOf :
    quotientMap F d I U ≫ quotientMapOf h U d I =
      h.app U ≫ quotientMap H d I U :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem quotientSection_mapOf :
    quotientSection F d I U ≫ quotientMapOf h U d I =
      h.app (zeroRS m) ≫ quotientSection H d I U :=
  pushout.inr_desc _ _ _

theorem weak_unionMap
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (h.app V)) :
    SSetW.IsWeakEquivalence (unionMap h U d I) := by
  have hh : WeakOn (h.app U) (collapseUnion F d I U) (collapseUnion H d I U) := by
    apply weakOn_finset_sup
    intro t ht hn
    have hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier :=
      fun c hc => mem_collapseIdx d I U (ht hc)
    rw [inf_piece F U hn hall, inf_piece H U hn hall]
    have h0 := inf_mem_zero fun c hc => (hall c hc).1
    have hU := inf_sub U hn fun c hc => (hall c hc).2
    rw [piece_of F U _ h0 hU, piece_of H U _ h0 hU]
    exact weakOn_range _ _ _ (h.app ⟨t.inf id, h0⟩)
      (h.naturality (incl hU)) (hw _ hU)
  exact hh.2

theorem weak_quotientMapOf
    (hw : ∀ V : RS m, V.carrier ⊆ U.carrier → SSetW.IsWeakEquivalence (h.app V)) :
    SSetW.IsWeakEquivalence (quotientMapOf h U d I) := by
  exact StableAdams.SectionedFibrationClassification.Univ.MonoGlueU.pushout_weq _ _ _ _ _ _ _
    (unionMap_ι h U d I).symm (unionMap_projection h U d I).symm
    (hw U le_rfl) (hw _ (zeroRS_le m U)) (weak_unionMap h U d I hw)

end StableAdams.ArithmeticFractureSquare.SingularQuotient

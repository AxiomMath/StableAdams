module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.ComponentwiseTerminal
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open WalkingParallelPair WalkingParallelPairHom

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

attribute [local instance] Classical.propDecidable

variable {X Y : Pointed.{u}} (a b : X ⟶ Y)

abbrev degreePairTypes : WalkingParallelPair ⥤ Type u :=
  parallelPair (TypeCat.ofHom a.toFun) (TypeCat.ofHom b.toFun)

abbrev degreePairElements := (degreePairTypes a b).Elements

abbrev sourceElement (x : X) : degreePairElements a b := .mk (obj := zero) x
abbrev targetElement (y : Y) : degreePairElements a b := .mk (obj := one) y

def degreeElementLabel (h : PairImagesDisjoint a b) (e : degreePairElements a b) :
    X ⊕ OutsidePairImages a b :=
  match e with
  | .mk (obj := zero) x => .inl x
  | .mk (obj := one) y => (degreeCoequalizerProjection a b h).toFun y

theorem degreeElementLabel_hom (h : PairImagesDisjoint a b)
    {e e' : degreePairElements a b} (f : e ⟶ e') :
    degreeElementLabel a b h e = degreeElementLabel a b h e' := by
  obtain @⟨i, x⟩ := e
  obtain @⟨j, y⟩ := e'
  obtain ⟨f, hf⟩ := f
  change WalkingParallelPairHom i j at f
  cases f with
  | id i =>
    change x = y at hf
    subst y
    rfl
  | left =>
    change a.toFun x = y at hf
    subst y
    exact (degreeCoequalizerProjection_left a b h x).symm
  | right =>
    change b.toFun x = y at hf
    subst y
    exact (degreeCoequalizerProjection_right a b h x).symm

/-- Keep the target basepoint as the single object of the reduced
basepoint component. The other objects retain their original labels. -/
def keepElement (e : degreePairElements a b) : Prop :=
  match e with
  | .mk (obj := zero) x => x ≠ X.point
  | .mk (obj := one) _ => True

abbrev keptElements := ObjectProperty.FullSubcategory (keepElement a b)

def keptLabel (h : PairImagesDisjoint a b) :
    keptElements a b ⥤ Discrete (X ⊕ OutsidePairImages a b) where
  obj e := ⟨degreeElementLabel a b h e.obj⟩
  map f := eqToHom (Discrete.ext (degreeElementLabel_hom a b h f.hom))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def rootElement (r : X ⊕ OutsidePairImages a b) : keptElements a b :=
  match r with
  | .inl x =>
    if h : x = X.point then ⟨targetElement a b Y.point, trivial⟩
    else ⟨sourceElement a b x, h⟩
  | .inr y => ⟨targetElement a b y.val, trivial⟩

theorem rootElement_label (h : PairImagesDisjoint a b) (r : X ⊕ OutsidePairImages a b) :
    (keptLabel a b h).obj (rootElement a b r) = ⟨r⟩ := by
  apply Discrete.ext
  cases r with
  | inl x =>
    by_cases he : x = X.point
    · change ((keptLabel a b h).obj (if hx : x = X.point then _ else _)).as = _
      rw [dite_eq_left he]
      subst x
      change (degreeCoequalizerProjection a b h).toFun Y.point = Sum.inl X.point
      exact (degreeCoequalizerProjection a b h).map_point
    · change ((keptLabel a b h).obj (if hx : x = X.point then _ else _)).as = _
      rw [dite_eq_right he]
      rfl
  | inr y => exact degreeCoequalizerProjection_outside a b h y

private theorem kept_hom_subsingleton (h : PairImagesDisjoint a b) (e e' : keptElements a b) :
    Subsingleton (e ⟶ e') := by
  obtain ⟨@⟨i, x⟩, hk⟩ := e
  obtain ⟨@⟨j, y⟩, hk'⟩ := e'
  refine ⟨fun f g => ?_⟩
  apply ObjectProperty.hom_ext
  apply Functor.Elements.Hom.ext
  obtain ⟨f, hf⟩ := f.hom
  obtain ⟨g, hg⟩ := g.hom
  change WalkingParallelPairHom i j at f g
  cases f <;> cases g <;> try rfl
  · change a.toFun x = y at hf
    change b.toFun x = y at hg
    exact (hk (h.cross x x (hf.trans hg.symm)).1).elim
  · change b.toFun x = y at hf
    change a.toFun x = y at hg
    exact (hk (h.cross x x (hg.trans hf.symm)).1).elim

private def keptArrowFromRoot (h : PairImagesDisjoint a b) (r : X ⊕ OutsidePairImages a b)
    (e : keptElements a b) (he : (keptLabel a b h).obj e = ⟨r⟩) : rootElement a b r ⟶ e := by
  have hr := congrArg Discrete.as he
  obtain ⟨@⟨i, y⟩, hy⟩ := e
  cases r with
  | inl x =>
    cases i with
    | zero =>
      change Sum.inl y = Sum.inl x at hr
      have hyx := Sum.inl.inj hr
      subst y
      have hx : x ≠ X.point := hy
      have ee : rootElement a b (.inl x) = ⟨sourceElement a b x, hx⟩ := by
        change (if h' : x = X.point then _ else _) = _
        rw [dite_eq_right hx]
      exact eqToHom ee
    | one =>
      change (degreeCoequalizerProjection a b h).toFun y = Sum.inl x at hr
      have hor := (degreeCoequalizerProjection_eq_inl_iff a b h y x).mp hr
      by_cases hx : x = X.point
      · subst x
        have hy' : y = Y.point := hor.elim
          (fun ha => ha.symm.trans a.map_point) (fun hb => hb.symm.trans b.map_point)
        subst y
        have ee : rootElement a b (.inl X.point) = ⟨targetElement a b Y.point, trivial⟩ := by
          change (if h' : X.point = X.point then _ else _) = _
          rw [dite_eq_left rfl]
        exact eqToHom ee
      · have ee : rootElement a b (.inl x) = ⟨sourceElement a b x, hx⟩ := by
          change (if h' : x = X.point then _ else _) = _
          rw [dite_eq_right hx]
        rw [ee]
        apply Classical.choice
        rcases hor with ha | hb
        · exact ⟨ObjectProperty.homMk ⟨left, ha⟩⟩
        · exact ⟨ObjectProperty.homMk ⟨right, hb⟩⟩
  | inr z =>
    cases i with
    | zero =>
      change (Sum.inl y : X ⊕ OutsidePairImages a b) = Sum.inr z at hr
      contradiction
    | one =>
      change (degreeCoequalizerProjection a b h).toFun y = Sum.inr z at hr
      have ey := (degreeCoequalizerProjection_eq_inr_iff a b h y z).mp hr
      subst y
      exact 𝟙 _

/-- Every fibre of the reduced degree category has an initial object.
The basepoint fibre has only the retained target point. -/
theorem keptLabel_hasInitialRoots (h : PairImagesDisjoint a b)
    (r : X ⊕ OutsidePairImages a b) (e : keptElements a b)
    (he : (keptLabel a b h).obj e = ⟨r⟩) : Nonempty (Unique (rootElement a b r ⟶ e)) :=
  ⟨⟨⟨keptArrowFromRoot a b h r e he⟩, fun f =>
    (kept_hom_subsingleton a b h _ _).elim f _⟩⟩

def keptLabelSmall (h : PairImagesDisjoint a b) :
    AsSmall.{u} (keptElements a b) ⥤ Discrete (X ⊕ OutsidePairImages a b) :=
  AsSmall.down ⋙ keptLabel a b h

theorem keptLabelNerve_weak (h : PairImagesDisjoint a b) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap (keptLabelSmall a b h)) := by
  apply StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory.nerveMap_discrete_weak'
  intro r
  refine ⟨AsSmall.up.obj (rootElement a b r), rootElement_label a b h r, ?_⟩
  intro e he
  obtain ⟨U⟩ := keptLabel_hasInitialRoots a b h r (AsSmall.down.obj e) he
  let _ : Unique (rootElement a b r ⟶ AsSmall.down.obj e) := U
  change Nonempty (Unique (ULift.{u} (rootElement a b r ⟶ AsSmall.down.obj e)))
  exact ⟨Equiv.ulift.unique⟩

abbrev keptBasepoint : keptElements a b := ⟨targetElement a b Y.point, trivial⟩

theorem kept_eq_basepoint_of_label (h : PairImagesDisjoint a b)
    (e : keptElements a b) (he : degreeElementLabel a b h e.obj = Sum.inl X.point) :
    e = keptBasepoint a b := by
  obtain ⟨@⟨i, y⟩, hy⟩ := e
  cases i with
  | zero =>
    change Sum.inl y = Sum.inl X.point at he
    exact (hy (Sum.inl.inj he)).elim
  | one =>
    change (degreeCoequalizerProjection a b h).toFun y = Sum.inl X.point at he
    have hor := (degreeCoequalizerProjection_eq_inl_iff a b h y X.point).mp he
    have hpoint : y = Y.point := hor.elim (fun e => e.symm.trans a.map_point)
      (fun e => e.symm.trans b.map_point)
    subst y
    rfl

private theorem keep_of_label_ne_basepoint (h : PairImagesDisjoint a b)
    (e : degreePairElements a b) (he : degreeElementLabel a b h e ≠ Sum.inl X.point) :
    keepElement a b e := by
  obtain @⟨i, y⟩ := e
  cases i with
  | zero =>
    intro hy
    apply he
    exact congrArg Sum.inl hy
  | one => trivial

private def collapseElement (h : PairImagesDisjoint a b) (e : degreePairElements a b) : keptElements a b :=
  if he : degreeElementLabel a b h e = Sum.inl X.point then keptBasepoint a b
  else ⟨e, keep_of_label_ne_basepoint a b h e he⟩

/-- Collapse the entire basepoint component in the degree category to its
target point and retain every other object and morphism. -/
def collapseDegreePairBasepoint (h : PairImagesDisjoint a b) :
    degreePairElements a b ⥤ keptElements a b where
  obj := collapseElement a b h
  map {e e'} f := by
    have hlabel := degreeElementLabel_hom a b h f
    unfold collapseElement
    by_cases he : degreeElementLabel a b h e = Sum.inl X.point
    · rw [dite_eq_left he, dite_eq_left (hlabel.symm.trans he)]
      exact 𝟙 _
    · have het : degreeElementLabel a b h e' ≠ Sum.inl X.point := hlabel ▸ he
      rw [dite_eq_right he, dite_eq_right het]
      exact ObjectProperty.homMk f
  map_id e := (kept_hom_subsingleton a b h _ _).elim _ _
  map_comp f g := (kept_hom_subsingleton a b h _ _).elim _ _

theorem collapseDegreePairBasepoint_obj_point (h : PairImagesDisjoint a b)
    {e : degreePairElements a b} (he : degreeElementLabel a b h e = Sum.inl X.point) :
    (collapseDegreePairBasepoint a b h).obj e = keptBasepoint a b :=
  dite_eq_left he

theorem collapseDegreePairBasepoint_obj_nonpoint (h : PairImagesDisjoint a b)
    {e : degreePairElements a b} (he : degreeElementLabel a b h e ≠ Sum.inl X.point) :
    ((collapseDegreePairBasepoint a b h).obj e).obj = e := by
  change (collapseElement a b h e).obj = _
  rw [collapseElement, dite_eq_right he]

theorem collapseDegreePairBasepoint_obj_kept (h : PairImagesDisjoint a b) (e : keptElements a b) :
    (collapseDegreePairBasepoint a b h).obj e.obj = e := by
  by_cases he : degreeElementLabel a b h e.obj = Sum.inl X.point
  · exact (collapseDegreePairBasepoint_obj_point a b h he).trans
      (kept_eq_basepoint_of_label a b h e he).symm
  · obtain ⟨e, hk⟩ := e
    change collapseElement a b h e = ⟨e, hk⟩
    rw [collapseElement, dite_eq_right he]

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

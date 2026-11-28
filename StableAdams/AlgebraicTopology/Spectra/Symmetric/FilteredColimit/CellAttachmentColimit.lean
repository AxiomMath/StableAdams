/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.SmallObject.Construction
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Colimits of one-step cell attachments have the left lifting property

For a family `f i : A i ⟶ B i` in a category with pushouts and the coproducts of the small object
construction (`SmallObject.functor f`, `SmallObject.ε f`), and for **any** diagram `H : K ⥤ Arrow C`,
the induced map of colimits of the one-step attachments

  `stepMap f H : colim_k (H k).left ⟶ colim_k (functorObj f (H k).hom)`

has the left lifting property with respect to every `(ofHoms f)`-injective map
(**`stepMap_llp`**). The lift is assembled stagewise, choosing one lift for each commutative square
`(f i, top, bottom)` against the fibration; since the chosen lift depends only on the square in the
target, the stagewise lifts are compatible with the transition maps (`liftOf_congr`).
-/

open CategoryTheory Limits MorphismProperty

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalPicardGroup.FilteredStable

universe w v u

variable {C : Type u} [Category.{v} C] {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)

section Lift

variable {X Y : C} {p : X ⟶ Y} (hp : (ofHoms f).rlp p)

/-- A chosen lift of a square of `f i` against `p`. -/
def liftOf (i : I) (a : A i ⟶ X) (b : B i ⟶ Y) (w : a ≫ p = f i ≫ b) : B i ⟶ X :=
  haveI := hp (f i) (ofHoms.mk i)
  (CommSq.mk w).lift

include hp in
lemma liftOf_fac_left (i : I) (a : A i ⟶ X) (b : B i ⟶ Y) (w : a ≫ p = f i ≫ b) :
    f i ≫ liftOf f hp i a b w = a :=
  haveI := hp (f i) (ofHoms.mk i)
  (CommSq.mk w).fac_left

include hp in
lemma liftOf_fac_right (i : I) (a : A i ⟶ X) (b : B i ⟶ Y) (w : a ≫ p = f i ≫ b) :
    liftOf f hp i a b w ≫ p = b :=
  haveI := hp (f i) (ofHoms.mk i)
  (CommSq.mk w).fac_right

lemma liftOf_congr (i : I) {a a' : A i ⟶ X} {b b' : B i ⟶ Y} (w : a ≫ p = f i ≫ b)
    (w' : a' ≫ p = f i ≫ b') (ha : a = a') (hb : b = b') :
    liftOf f hp i a b w = liftOf f hp i a' b' w' := by
  subst ha hb; rfl

end Lift

variable [HasPushouts C]
  [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f πX)) C]

variable {K : Type*} [Category K] (H : K ⥤ Arrow C)
  [HasColimit (H ⋙ Arrow.leftFunc)] [HasColimit (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc)]

/-- The map of colimits of one-step cell attachments. -/
abbrev stepMap : colimit (H ⋙ Arrow.leftFunc) ⟶ colimit (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) :=
  colimMap (Functor.whiskerLeft H (Functor.whiskerRight (SmallObject.ε f) Arrow.leftFunc))

lemma ι_stepMap (k : K) :
    colimit.ι (H ⋙ Arrow.leftFunc) k ≫ stepMap f H =
      SmallObject.ιFunctorObj f (H.obj k).hom ≫ colimit.ι (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) k :=
  ι_colimMap _ _

section Assemble

variable {f H} {X Y : C} {p : X ⟶ Y} (hp : (ofHoms f).rlp p)
  (t : colimit (H ⋙ Arrow.leftFunc) ⟶ X) (b : colimit (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) ⟶ Y)
  (sq : t ≫ p = stepMap f H ≫ b)

/-- The bottom map of the cell square attached to an index `x` at stage `k`. -/
abbrev cellBot (k : K) (x : SmallObject.FunctorObjIndex f (H.obj k).hom) : B x.i ⟶ Y :=
  Sigma.ι (SmallObject.functorObjTgtFamily f (H.obj k).hom) x ≫ SmallObject.ρFunctorObj f (H.obj k).hom ≫
    colimit.ι (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) k ≫ b

include sq in
lemma cell_w (k : K) (x : SmallObject.FunctorObjIndex f (H.obj k).hom) :
    (x.t ≫ colimit.ι (H ⋙ Arrow.leftFunc) k ≫ t) ≫ p = f x.i ≫ cellBot b k x := by
  have hx := x.comm
  have e := ι_stepMap f H k
  have e1 : (colimit.ι (H ⋙ Arrow.leftFunc) k ≫ t) ≫ p =
      SmallObject.ιFunctorObj f (H.obj k).hom ≫ colimit.ι (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) k ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (colimit.ι (H ⋙ Arrow.leftFunc) k ≫ ·) sq).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) e).trans (Category.assoc _ _ _))))
  refine (Category.assoc _ _ _).trans ((congrArg (x.t ≫ ·) e1).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx.symm).trans ?_)
  simp only [Category.assoc]

/-- The lift at stage `k`. -/
def stageLift (k : K) : SmallObject.functorObj f (H.obj k).hom ⟶ X :=
  pushout.desc (colimit.ι (H ⋙ Arrow.leftFunc) k ≫ t)
    (Sigma.desc fun x => liftOf f hp x.i (x.t ≫ colimit.ι (H ⋙ Arrow.leftFunc) k ≫ t) (cellBot b k x)
      (cell_w t b sq k x))
    (by
      apply Sigma.hom_ext
      intro x
      refine (Sigma.ι_desc_assoc _ _ _).trans
        ((liftOf_fac_left f hp x.i _ _ (cell_w t b sq k x)).symm.trans ?_)
      simp)

include sq in
lemma stage_w (k : K) :
    (colimit.ι (H ⋙ Arrow.leftFunc) k ≫ t) ≫ p =
      SmallObject.ιFunctorObj f (H.obj k).hom ≫ colimit.ι (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) k ≫ b :=
  (Category.assoc _ _ _).trans ((congrArg (colimit.ι (H ⋙ Arrow.leftFunc) k ≫ ·) sq).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) (ι_stepMap f H k)).trans (Category.assoc _ _ _))))

omit [HasColimit (H ⋙ Arrow.leftFunc)] [HasColimit (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc)] in
lemma ρ_functorMap {k k' : K} (u : k ⟶ k') :
    SmallObject.ρFunctorObj f (H.obj k).hom ≫ SmallObject.functorMap f (H.map u) =
      SmallObject.functorMapTgt f (H.map u) ≫ SmallObject.ρFunctorObj f (H.obj k').hom :=
  pushout.inr_desc _ _ _

/-- **Compatibility of the stagewise lifts.** -/
lemma stageLift_naturality {k k' : K} (u : k ⟶ k') :
    SmallObject.functorMap f (H.map u) ≫ stageLift hp t b sq k' = stageLift hp t b sq k := by
  apply pushout.hom_ext
  · rw [← Category.assoc, SmallObject.ιFunctorObj_naturality, Category.assoc]
    simp only [stageLift, pushout.inl_desc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) (colimit.w (H ⋙ Arrow.leftFunc) u))
  · rw [← Category.assoc, ρ_functorMap, Category.assoc]
    apply Sigma.hom_ext
    intro x
    rw [SmallObject.ι_functorMapTgt_assoc f (H.map u) x.i x.t x.b x.w _ rfl _ rfl]
    simp only [stageLift, pushout.inr_desc, Sigma.ι_desc]
    apply liftOf_congr
    · exact (Category.assoc _ _ _).trans (congrArg (x.t ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ t) (colimit.w (H ⋙ Arrow.leftFunc) u))))
    · have hw := colimit.w (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) u
      symm
      calc Sigma.ι (SmallObject.functorObjTgtFamily f (H.obj k).hom) x ≫ SmallObject.ρFunctorObj f (H.obj k).hom ≫
            colimit.ι (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) k ≫ b
          = Sigma.ι (SmallObject.functorObjTgtFamily f (H.obj k).hom) x ≫
              (SmallObject.ρFunctorObj f (H.obj k).hom ≫ SmallObject.functorMap f (H.map u)) ≫
                colimit.ι (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) k' ≫ b := by
            rw [← hw]; simp only [Category.assoc]; rfl
        _ = _ := by
            rw [ρ_functorMap, Category.assoc, ← Category.assoc (Sigma.ι _ x),
              SmallObject.ι_functorMapTgt f (H.map u) x.i x.t x.b x.w _ rfl _ rfl]

/-- The cocone of stagewise lifts. -/
def liftCocone : Cocone (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) where
  pt := X
  ι :=
    { app := stageLift hp t b sq
      naturality := by
        intro _ _ u
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        exact stageLift_naturality hp t b sq u }

/-- The assembled lift. -/
def liftMap : colimit (H ⋙ SmallObject.functor f ⋙ Arrow.leftFunc) ⟶ X :=
  colimit.desc _ (liftCocone hp t b sq)

end Assemble

/-- **Colimits of one-step cell attachments have the left lifting property** against every
`(ofHoms f)`-injective map. -/
theorem stepMap_llp : (ofHoms f).rlp.llp (stepMap f H) := by
  intro X Y p hp
  refine ⟨fun {t b} sq => ⟨⟨{ l := liftMap hp t b sq.w, fac_left := ?_, fac_right := ?_ }⟩⟩⟩
  · apply colimit.hom_ext
    intro k
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ liftMap hp t b sq.w) (ι_stepMap f H k)).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    erw [colimit.ι_desc]
    exact pushout.inl_desc _ _ _
  · apply colimit.hom_ext
    intro k
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [colimit.ι_desc]
    change stageLift hp t b sq.w k ≫ p = _
    apply pushout.hom_ext
    · simp only [stageLift, pushout.inl_desc_assoc]
      exact stage_w t b sq.w k
    · apply Sigma.hom_ext
      intro x
      simp only [stageLift, pushout.inr_desc_assoc, Sigma.ι_desc_assoc]
      exact liftOf_fac_right f hp _ _ _ _

end StableAdams.PLocalPicardGroup.FilteredStable

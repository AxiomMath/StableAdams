module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.OrderedTensorSection
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Iterated forward comparisons in May's category

For an object `a` of May's category and a duplicate-free list `l` of non-basepoints,
`itHom a l : a_{{a₀} ∪ l} → ⊗_{s ∈ l} a_{{a₀, s}}` is the iterated forward comparison. It
splits along concatenation (`itVal_append`) and changes by the corresponding shuffle when the
list is permuted (`itVal_act`). These give the natural transformation `γ : 𝟭 ⟶ J ∘ P` of
`may-category-product-equivalence`.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

open RigidSubset Shuffle PermCat

universe u w

variable {P : PermCat.{u}} {A : Type w} [DecidableEq A] {a₀ : A}

/-- The pointed subset `{a₀} ∪ l`. -/
def ofList (l : List {s : A // s ≠ a₀}) : RigidSubset A a₀ :=
  ⟨insert a₀ (l.map Subtype.val).toFinset, Finset.mem_insert_self _ _⟩

lemma mem_ofList {l : List {s : A // s ≠ a₀}} {x : A} :
    x ∈ (ofList l).carrier ↔ x = a₀ ∨ ∃ s ∈ l, (s : A) = x := by
  simp [ofList]

lemma ofList_nil : ofList ([] : List {s : A // s ≠ a₀}) = ⊥ := by
  ext x; simp [mem_ofList]

lemma ofList_append (l m : List {s : A // s ≠ a₀}) : ofList (l ++ m) = ofList l ⊔ ofList m := by
  ext x
  simp only [mem_ofList, sup_carrier, Finset.mem_union, List.mem_append]
  constructor
  · rintro (h | ⟨s, hs | hs, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
  · rintro ((h | ⟨s, hs, rfl⟩) | (h | ⟨s, hs, rfl⟩))
    · exact Or.inl h
    · exact Or.inr ⟨s, Or.inl hs, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, Or.inr hs, rfl⟩

lemma ofList_cons (s : {s : A // s ≠ a₀}) (l : List {s : A // s ≠ a₀}) :
    ofList (s :: l) = single s ⊔ ofList l := by
  rw [show s :: l = [s] ++ l from rfl, ofList_append]
  congr 1

lemma disj_ofList {l m : List {s : A // s ≠ a₀}} (h : ∀ s ∈ l, s ∉ m) :
    Disj (ofList l) (ofList m) := by
  rw [disj_iff]
  intro x hl hm
  rw [mem_ofList] at hl hm
  rcases hl with hl | ⟨s, hs, rfl⟩
  · exact hl
  rcases hm with hm | ⟨t, ht, hts⟩
  · exact hm
  · exact absurd (Subtype.ext hts ▸ ht) (h s hs)

lemma ofList_perm {l m : List {s : A // s ≠ a₀}} (h : l.Perm m) : ofList l = ofList m := by
  ext x; simp only [mem_ofList]; simp [h.mem_iff]

lemma ofList_ordList [LinearOrder A] (S : RigidSubset A a₀) : ofList (ordList S) = S := by
  ext x
  rw [mem_ofList]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact S.base_mem
    · exact mem_ordList.1 hs
  · intro hx
    by_cases h : x = a₀
    · exact Or.inl h
    · exact Or.inr ⟨⟨x, h⟩, mem_ordList.2 hx, rfl⟩

lemma disj_single_ofList {s : {s : A // s ≠ a₀}} {l : List {s : A // s ≠ a₀}} (h : s ∉ l) :
    Disj (single s) (ofList l) := by
  have := disj_ofList (l := [s]) (m := l) (by simpa using h)
  rwa [show ofList [s] = single s by rw [ofList_cons, ofList_nil, sup_bot]] at this

variable (a : MayObj P A a₀)

/-- The family of singleton objects of `a`. -/
abbrev singles : {s : A // s ≠ a₀} → P.Obj := fun s => a.ob (single s)

/-- The iterated forward comparison `a_{{a₀} ∪ l} → ⊗_{s ∈ l} a_{{a₀,s}}`. -/
def itHom : (l : List {s : A // s ≠ a₀}) → l.Nodup → (a.ob (ofList l) ⟶ tensorFam (singles a) l)
  | [], _ => eqToHom (by rw [ofList_nil, a.ob_bot]; rfl)
  | s :: l, h =>
      eqToHom (congrArg a.ob (ofList_cons s l)) ≫
        a.cmp (single s) (ofList l) (disj_single_ofList (List.nodup_cons.1 h).1) ≫
          (singles a s ◁ itHom l (List.nodup_cons.1 h).2)

/-- The arrow underlying the iterated comparison. -/
def itVal (l : List {s : A // s ≠ a₀}) (h : l.Nodup) : P.Mor :=
  ((itHom a l h : _ ⟶ _) : ArrowCat.Hom _ _ _).val

lemma src_itVal (l : List {s : A // s ≠ a₀}) (h : l.Nodup) : P.src (itVal a l h) = a.ob (ofList l) :=
  ((itHom a l h : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_itVal (l : List {s : A // s ≠ a₀}) (h : l.Nodup) :
    P.tgt (itVal a l h) = tensorFam (singles a) l :=
  ((itHom a l h : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

lemma itVal_nil (h) : itVal a [] h = P.ident (a.ob (ofList [])) := ArrowCat.eqToHom_val _

lemma itVal_cons (s : {s : A // s ≠ a₀}) (l : List {s : A // s ≠ a₀}) (h : (s :: l).Nodup) :
    itVal a (s :: l) h = P.comp
      ((a.cmp (single s) (ofList l) (disj_single_ofList (List.nodup_cons.1 h).1) : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val
      (P.tensorMor (P.ident (singles a s)) (itVal a l (List.nodup_cons.1 h).2))
      (by rw [((a.cmp _ _ _ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq, P.src_tensor, P.src_ident,
        src_itVal]; rfl) := by
  unfold itVal
  rw [itHom]
  exact (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
    (ArrowCat.ident_comp' P.toArrowCat _ _ _)

/-! ### Arrow-level comparison calculus -/

namespace MayObj

variable {a}

/-- The arrow underlying a comparison. -/
def cmpVal (a : MayObj P A a₀) (S T : RigidSubset A a₀) (h : Disj S T) : P.Mor :=
  ((a.cmp S T h : _ ⟶ _) : ArrowCat.Hom _ _ _).val

lemma src_cmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    P.src (a.cmpVal S T h) = a.ob (S ⊔ T) := ((a.cmp S T h : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_cmpVal (S T : RigidSubset A a₀) (h : Disj S T) :
    P.tgt (a.cmpVal S T h) = P.tensorOb (a.ob S) (a.ob T) :=
  ((a.cmp S T h : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

lemma cmpVal_congr {S S' T T' : RigidSubset A a₀} (hS : S = S') (hT : T = T') (h : Disj S T)
    (h' : Disj S' T') : a.cmpVal S T h = a.cmpVal S' T' h' := by
  subst hS hT; rfl

lemma cmpVal_bot_left (T : RigidSubset A a₀) (h : Disj ⊥ T) :
    a.cmpVal ⊥ T h = P.ident (a.ob (⊥ ⊔ T)) := by
  unfold cmpVal; rw [a.cmp_bot_left]; exact ArrowCat.eqToHom_val _

lemma cmpVal_bot_right (S : RigidSubset A a₀) (h : Disj S ⊥) :
    a.cmpVal S ⊥ h = P.ident (a.ob (S ⊔ ⊥)) := by
  unfold cmpVal; rw [a.cmp_bot_right]; exact ArrowCat.eqToHom_val _

lemma cmpVal_assoc (R S T : RigidSubset A a₀) (hRS : Disj R S) (hST : Disj S T)
    (h₁ : Disj (R ⊔ S) T) (h₂ : Disj R (S ⊔ T)) (e₁ e₂) :
    P.comp (a.cmpVal (R ⊔ S) T h₁) (P.tensorMor (a.cmpVal R S hRS) (P.ident (a.ob T))) e₁ =
      P.comp (a.cmpVal R (S ⊔ T) h₂) (P.tensorMor (P.ident (a.ob R)) (a.cmpVal S T hST)) e₂ := by
  have := congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (a.cmp_assoc R S T hRS hST h₁ h₂)
  refine this.trans ?_
  refine (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans ?_
  refine (ArrowCat.ident_comp' P.toArrowCat _ _ _).trans ?_
  exact ArrowCat.comp_congr P.toArrowCat rfl (ArrowCat.comp_ident' P.toArrowCat _ _ _) _

lemma cmpVal_sym (S T : RigidSubset A a₀) (h : Disj S T) (h' : Disj T S) (e) :
    P.comp (a.cmpVal S T h) (P.sym (a.ob S) (a.ob T)) e = a.cmpVal T S h' := by
  have := congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (a.cmp_sym S T h h')
  refine this.trans ?_
  exact (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
    (ArrowCat.ident_comp' P.toArrowCat _ _ _)

end MayObj

open MayObj

lemma src_mapVal {ι : Type*} {y z : ι → P.Obj} (φ : ∀ k, y k ⟶ z k) (l : List ι) :
    P.src (mapVal φ l) = tensorFam y l := ((mapFam φ l : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_mapVal {ι : Type*} {y z : ι → P.Obj} (φ : ∀ k, y k ⟶ z k) (l : List ι) :
    P.tgt (mapVal φ l) = tensorFam z l := ((mapFam φ l : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

attribute [local simp] src_mapVal tgt_mapVal PermCat.src_tensor PermCat.tgt_tensor ArrowCat.src_ident ArrowCat.tgt_ident
  ArrowCat.src_comp ArrowCat.tgt_comp src_cmpVal tgt_cmpVal src_itVal tgt_itVal ofList_cons
  ofList_append tensorFam_cons PermCat.tensorOb_assoc ArrowCat.Hom.src_eq ArrowCat.Hom.tgt_eq
  PermCat.src_sym PermCat.tgt_sym PermCat.unit_tensorOb PermCat.tensorOb_unit src_swapVal tgt_swapVal
  src_wordVal tgt_wordVal

/-- Splitting of iterated comparisons along concatenation. -/
theorem itVal_append : ∀ (l m : List {s : A // s ≠ a₀}) (hlm : (l ++ m).Nodup) (hd) (e),
    P.comp (a.cmpVal (ofList l) (ofList m) hd)
      (P.tensorMor (itVal a l (List.nodup_append.1 hlm).1) (itVal a m (List.nodup_append.1 hlm).2.1))
      e = itVal a (l ++ m) hlm
  | [], m, hlm, hd, e => by
    have hob : a.ob (ofList []) = P.unit := by rw [ofList_nil]; exact a.ob_bot
    refine (ArrowCat.comp_congr P.toArrowCat ((cmpVal_congr ofList_nil rfl hd (disj_bot_left _)).trans
      (cmpVal_bot_left _ _)) ?_ _).trans (ArrowCat.ident_comp' P.toArrowCat _ _ _)
    rw [itVal_nil, hob]
    exact P.unit_tensorMor _
  | s :: l, m, hlm, hd, e => by
    have hnd := List.nodup_cons.1 hlm
    have hl' : (l ++ m).Nodup := hnd.2
    have hsl : s ∉ l := fun h => hnd.1 (List.mem_append_left _ h)
    have hsm : s ∉ m := fun h => hnd.1 (List.mem_append_right _ h)
    have dLM : Disj (ofList l) (ofList m) := disj_ofList fun t ht htm =>
      (List.nodup_append.1 hl').2.2 t ht t htm rfl
    have d3 : Disj (single s) (ofList l) := disj_single_ofList hsl
    have dsM : Disj (single s) (ofList m) := disj_single_ofList hsm
    have hd' : Disj (single s ⊔ ofList l) (ofList m) := disj_sup_left dsM dLM
    have dsLM : Disj (single s) (ofList l ⊔ ofList m) := disj_sup_right d3 dsM
    have ih := itVal_append l m hl' dLM (by simp)
    refine (ArrowCat.comp_congr P.toArrowCat rfl
      ((congrArg (fun f => P.tensorMor f (itVal a m (List.nodup_append.1 hlm).2.1))
        (itVal_cons a s l (List.nodup_append.1 hlm).1)).trans
      ((congrArg (P.tensorMor _)
        (ArrowCat.ident_comp' P.toArrowCat (a.ob (ofList m)) _ (by simp)).symm).trans
        (P.tensor_comp _ _ _ _ _ _))) _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ (by simp) _ (by simp) _).symm.trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat
      ((ArrowCat.comp_congr P.toArrowCat (cmpVal_congr (ofList_cons s l) rfl hd hd') rfl _).trans
        (cmpVal_assoc _ _ _ d3 dLM hd' dsLM _ (by simp))) rfl _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ _ (by simp) _ (by simp)).trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat rfl
      ((ArrowCat.comp_congr P.toArrowCat rfl (P.tensorMor_assoc _ _ _) _).trans
        ((P.tensor_comp _ _ _ _ (by simp) (by simp)).symm.trans
          (congrArg₂ P.tensorMor (ArrowCat.ident_comp' P.toArrowCat _ _ _) ih))) _).trans ?_
    refine Eq.trans ?_ (itVal_cons a s (l ++ m) hlm).symm
    exact ArrowCat.comp_congr P.toArrowCat (cmpVal_congr rfl (ofList_append l m).symm _ _) rfl _

lemma itVal_congr {l l' : List {s : A // s ≠ a₀}} (h : l = l') (hl : l.Nodup) (hl' : l'.Nodup) :
    itVal a l hl = itVal a l' hl' := by subst h; rfl

lemma ofList_singleton (s : {s : A // s ≠ a₀}) : ofList [s] = single s := by
  rw [ofList_cons, ofList_nil, sup_bot]

lemma itVal_singleton (s : {s : A // s ≠ a₀}) (h : [s].Nodup) :
    itVal a [s] h = P.ident (a.ob (ofList [s])) := by
  rw [itVal_cons]
  refine (ArrowCat.comp_congr P.toArrowCat
    (cmpVal_congr rfl ofList_nil _ (disj_bot_right _)) (by rw [itVal_nil, ofList_nil, a.ob_bot,
      P.tensor_ident]) _).trans ?_
  refine ((ArrowCat.comp_congr P.toArrowCat (cmpVal_bot_right _ _) rfl _).trans
    (ArrowCat.ident_comp' P.toArrowCat _ _ _)).trans ?_
  rw [P.tensorOb_unit, ofList_singleton]

lemma itVal_pair (s t : {s : A // s ≠ a₀}) (h : [s, t].Nodup) (hd : Disj (single s) (single t)) :
    itVal a [s, t] h = a.cmpVal (single s) (single t) hd := by
  rw [itVal_cons]
  refine (ArrowCat.comp_congr P.toArrowCat (cmpVal_congr rfl (ofList_singleton t) _ hd)
    (by rw [itVal_singleton, P.tensor_ident]) _).trans ?_
  exact ArrowCat.comp_ident' P.toArrowCat _ _ _

lemma perm_swapAt {α : Type*} : ∀ (i : ℕ) (l : List α), (swapAt i l).Perm l
  | 0, [] => List.Perm.refl _
  | 0, [_] => List.Perm.refl _
  | 0, _ :: _ :: _ => List.Perm.swap _ _ _
  | _ + 1, [] => List.Perm.refl _
  | i + 1, _ :: l => (perm_swapAt i l).cons _

/-- A single adjacent swap of the list changes the iterated comparison by the swap. -/
theorem itVal_swapAt : ∀ (i : ℕ) (l : List {s : A // s ≠ a₀}) (hl : l.Nodup)
    (hl' : (swapAt i l).Nodup) (e),
    itVal a (swapAt i l) hl' = P.comp (itVal a l hl) (swapVal (singles a) i l) e
  | 0, [], hl, hl', e => (ArrowCat.comp_ident' P.toArrowCat _ _ _).symm
  | 0, [_], hl, hl', e => (ArrowCat.comp_ident' P.toArrowCat _ _ _).symm
  | 0, s :: t :: l, hl, hl', e => by
    have hst : ∀ x ∈ [s, t], x ∉ l := fun x hx hxl =>
      (List.nodup_append.1 (show ([s, t] ++ l).Nodup from hl)).2.2 x hx x hxl rfl
    have hts : ∀ x ∈ [t, s], x ∉ l := fun x hx hxl => hst x (by simp at hx ⊢; tauto) hxl
    have hA := itVal_append a [s, t] l hl (disj_ofList hst) (by simp)
    have hB := itVal_append a [t, s] l hl' (disj_ofList hts) (by simp)
    have hsT : Disj (single s) (single t) := by
      have := disj_single_ofList (s := s) (l := [t])
        (fun h => (List.nodup_cons.1 hl).1 (List.mem_cons.2 (Or.inl (List.mem_singleton.1 h))))
      rwa [ofList_singleton] at this
    refine Eq.symm ?_
    refine (ArrowCat.comp_congr P.toArrowCat hA.symm (swapVal_zero (singles a) s t l) _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ _ (by simp) _ (by simp)).trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat rfl (P.tensor_comp _ _ _ _ (by simp) (by simp)).symm _).trans ?_
    refine Eq.trans ?_ hB
    refine ArrowCat.comp_congr P.toArrowCat (cmpVal_congr (ofList_perm (List.Perm.swap t s [])) rfl _ _)
      (congrArg₂ P.tensorMor ?_ (ArrowCat.comp_ident' P.toArrowCat _ _ _)) _
    refine ((ArrowCat.comp_congr P.toArrowCat (itVal_pair a s t _ hsT) rfl _).trans
      (cmpVal_sym _ _ hsT (disj_comm hsT) _)).trans (itVal_pair a t s _ (disj_comm hsT)).symm
  | _ + 1, [], hl, hl', e => (ArrowCat.comp_ident' P.toArrowCat _ _ _).symm
  | i + 1, s :: l, hl, hl', e => by
    have hl₁ := (List.nodup_cons.1 hl).2
    have hl₂ : (swapAt i l).Nodup := (perm_swapAt i l).nodup_iff.2 hl₁
    have ih := itVal_swapAt i l hl₁ hl₂ (by rw [tgt_itVal, src_swapVal])
    refine (itVal_cons a s (swapAt i l) hl').trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat
      (cmpVal_congr rfl (ofList_perm (perm_swapAt i l)) _ (disj_single_ofList (List.nodup_cons.1 hl).1))
      ((congrArg (P.tensorMor _) ih).trans ((congrArg (fun f => P.tensorMor f _)
        (ArrowCat.comp_ident' P.toArrowCat (P.ident (singles a s)) (singles a s) (by simp)).symm).trans
        (P.tensor_comp _ _ _ _ (by simp) (by simp)))) _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ (by simp) _ (by simp) _).symm.trans ?_
    exact ArrowCat.comp_congr P.toArrowCat (itVal_cons a s l hl).symm rfl _

/-- Permuting the list changes the iterated comparison by the corresponding shuffle. -/
theorem itVal_act : ∀ (w : List ℕ) (l : List {s : A // s ≠ a₀}) (hl : l.Nodup)
    (hl' : (act w l).Nodup) (e),
    itVal a (act w l) hl' = P.comp (itVal a l hl) (wordVal (singles a) w l) e
  | [], l, hl, hl', e => (ArrowCat.comp_ident' P.toArrowCat _ _ _).symm
  | i :: w, l, hl, hl', e => by
    have hl₂ : (swapAt i l).Nodup := (perm_swapAt i l).nodup_iff.2 hl
    refine (itVal_act w (swapAt i l) hl₂ hl' (by simp)).trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat (itVal_swapAt a i l hl hl₂ (by simp)) rfl _).trans ?_
    exact ArrowCat.assoc' P.toArrowCat _ _ _ _ _ _ _

lemma app_val_congr {a b : MayObj P A a₀} (f : a ⟶ b) {S S' : RigidSubset A a₀} (h : S = S') :
    ((f : MayObj.Hom a b).app S : ArrowCat.Hom _ _ _).val = ((f : MayObj.Hom a b).app S' : ArrowCat.Hom _ _ _).val := by
  subst h; rfl

/-- Iterated comparisons are natural in May arrows. -/
theorem itVal_natural {b : MayObj P A a₀} (f : a ⟶ b) : ∀ (l : List {s : A // s ≠ a₀}) (hl : l.Nodup)
    (e e'),
    P.comp ((f : MayObj.Hom a b).app (ofList l) : ArrowCat.Hom _ _ _).val (itVal b l hl) e =
      P.comp (itVal a l hl) (mapVal (fun s => (f : MayObj.Hom a b).app (single s)) l) e'
  | [], hl, e, e' => by
    have h0 : ((f : MayObj.Hom a b).app (ofList []) : ArrowCat.Hom _ _ _).val = P.ident (a.ob (ofList [])) := by
      rw [app_val_congr f ofList_nil, (f : MayObj.Hom a b).app_bot, ArrowCat.eqToHom_val, ofList_nil]
    have hr : P.comp (itVal a [] hl) (mapVal (fun s => (f : MayObj.Hom a b).app (single s)) []) e' =
        P.ident (a.ob (ofList [])) :=
      (ArrowCat.comp_ident' P.toArrowCat (itVal a [] hl) P.unit e').trans (itVal_nil a hl)
    refine ((ArrowCat.comp_congr P.toArrowCat h0 (itVal_nil b hl) _).trans
      (ArrowCat.ident_comp' P.toArrowCat _ _ _)).trans (Eq.trans ?_ hr.symm)
    rw [ofList_nil, a.ob_bot, b.ob_bot]
  | s :: l, hl, e, e' => by
    have hl₁ := (List.nodup_cons.1 hl).2
    have d := disj_single_ofList (s := s) (l := l) (List.nodup_cons.1 hl).1
    have ih := itVal_natural f l hl₁ (by simp) (by simp [mapVal])
    have hnat := congrArg (fun g => ((g : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
      ((f : MayObj.Hom a b).naturality (single s) (ofList l) d)
    refine (ArrowCat.comp_congr P.toArrowCat rfl (itVal_cons b s l hl) _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ (by simp) _ (by simp) _).symm.trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat
      ((ArrowCat.comp_congr P.toArrowCat (app_val_congr f (ofList_cons s l)) rfl _).trans hnat.symm)
      rfl _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ _ (by simp) _ (by simp)).trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat rfl
      ((P.tensor_comp _ _ _ _ (by simp) (by simp)).symm.trans
        ((congrArg₂ P.tensorMor
          ((ArrowCat.comp_ident' P.toArrowCat _ _ _).trans (ArrowCat.ident_comp' P.toArrowCat (a.ob (single s))
            (((f : MayObj.Hom a b).app (single s) : _ ⟶ _) : ArrowCat.Hom _ _ _).val (by simp)).symm)
          ih).trans (P.tensor_comp _ _ _ _ (by simp) (by simp)))) _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ (by simp) _ (by simp) _).symm.trans ?_
    exact ArrowCat.comp_congr P.toArrowCat (itVal_cons a s l hl).symm rfl _

lemma isIso_itHom : ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup), IsIso (itHom a l h)
  | [], _ => by unfold itHom; infer_instance
  | s :: l, h => by
    have := a.isIso_cmp (single s) (ofList l) (disj_single_ofList (List.nodup_cons.1 h).1)
    have := isIso_itHom l (List.nodup_cons.1 h).2
    rw [itHom]; infer_instance

namespace MayObj

/-- A May arrow with invertible components is an isomorphism. -/
lemma isIso_of_app {b : MayObj P A a₀} (f : a ⟶ b) (hf : ∀ S, IsIso ((f : Hom a b).app S)) :
    IsIso f := by
  let g : Hom b a :=
    { app := fun S => inv ((f : Hom a b).app S)
      app_bot := by simp [(f : Hom a b).app_bot]
      naturality := fun S T h => by
        rw [IsIso.eq_inv_comp, ← Category.assoc, ← (f : Hom a b).naturality, Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
        simp }
  refine ⟨⟨g, hom_ext fun S => ?_, hom_ext fun S => ?_⟩⟩
  · exact IsIso.hom_inv_id _
  · exact IsIso.inv_hom_id _

end MayObj

/-! ### The unit object -/

namespace MayObj

variable (P A a₀) in
/-- The unit object of May's category: every `a_S` is the unit and every comparison is the
identity. -/
def unitObj : MayObj P A a₀ where
  ob _ := P.unit
  ob_bot := rfl
  cmp S T _ := (ArrowCat.identIso _ (P.tensorOb_unit P.unit).symm).hom
  isIso_cmp _ _ _ := inferInstance
  cmp_bot_left _ _ := ArrowCat.hom_ext (ArrowCat.eqToHom_val _).symm
  cmp_bot_right _ _ := ArrowCat.hom_ext (ArrowCat.eqToHom_val _).symm
  cmp_assoc R S T _ _ _ _ := ArrowCat.hom_ext (by
    refine (ArrowCat.comp_congr P.toArrowCat rfl (P.tensor_ident _ _) _).trans
      ((ArrowCat.comp_ident' P.toArrowCat _ _ _).trans ?_)
    refine Eq.symm ((ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
      ((ArrowCat.ident_comp' P.toArrowCat _ _ _).trans
        ((ArrowCat.ident_comp' P.toArrowCat _ _ _).trans
          ((ArrowCat.comp_ident' P.toArrowCat _ _ _).trans ?_))))
    exact (P.tensor_ident _ _).trans (congrArg P.ident (P.tensorOb_unit _)))
  cmp_sym S T _ _ := ArrowCat.hom_ext (by
    refine (ArrowCat.comp_congr P.toArrowCat rfl (P.sym_unit_left _) _).trans
      ((ArrowCat.comp_ident' P.toArrowCat _ _ _).trans ?_)
    refine Eq.symm ((ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
      ((ArrowCat.ident_comp' P.toArrowCat _ _ _).trans ?_))
    rfl)

end MayObj

section Gamma

variable [LinearOrder A]

/-- The component `γ_S : a_S → ⊗_{s ∈ S} a_{{a₀,s}}`. -/
noncomputable def gammaApp (S : RigidSubset A a₀) : a.ob S ⟶ (sectionObj (singles a)).ob S :=
  eqToHom (congrArg a.ob (ofList_ordList S).symm) ≫ itHom a (ordList S) (ordList_nodup S)

lemma gammaApp_val (S : RigidSubset A a₀) :
    ((gammaApp a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = itVal a (ordList S) (ordList_nodup S) :=
  (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
    (ArrowCat.ident_comp' P.toArrowCat _ _ _)

/-- `γ_a : a → J(P a)`, a May arrow. -/
noncomputable def gammaHom : a ⟶ (restriction P A a₀ ⋙ maySection P A a₀).obj a where
  app S := gammaApp a S
  app_bot := by
    apply ArrowCat.hom_ext
    rw [gammaApp_val, itVal_congr a ordList_bot _ List.nodup_nil, itVal_nil, ArrowCat.eqToHom_val,
      ofList_nil]
  naturality S T h := by
    apply ArrowCat.hom_ext
    change P.comp (a.cmpVal S T h) (P.tensorMor ((gammaApp a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val
      ((gammaApp a T : _ ⟶ _) : ArrowCat.Hom _ _ _).val) _ =
      P.comp ((gammaApp a (S ⊔ T) : _ ⟶ _) : ArrowCat.Hom _ _ _).val
        (wordVal (singles a) (cmpWord S T h) (ordList (S ⊔ T))) _
    have hnd : (ordList S ++ ordList T).Nodup := (ordList_sup_perm h).nodup_iff.1 (ordList_nodup _)
    refine Eq.trans ?_ (ArrowCat.comp_congr P.toArrowCat (gammaApp_val a _).symm rfl (by simp))
    refine Eq.trans ?_ (itVal_act a _ _ (ordList_nodup _) (by rw [act_cmpWord]; exact hnd) (by simp))
    refine Eq.trans ?_ (itVal_congr a (act_cmpWord S T h).symm hnd _)
    refine Eq.trans ?_ (itVal_append a (ordList S) (ordList T) hnd
      (disj_ofList fun x hx hxT => (List.nodup_append.1 hnd).2.2 x hx x hxT rfl) (by simp))
    exact ArrowCat.comp_congr P.toArrowCat
      (cmpVal_congr (ofList_ordList S).symm (ofList_ordList T).symm _ _)
      (congrArg₂ P.tensorMor (gammaApp_val a S) (gammaApp_val a T)) _

variable (P A a₀) in
/-- May's transformation `γ : 𝟭 ⟶ J ∘ P` by iterated forward comparisons. -/
noncomputable def gamma : 𝟭 (MayObj P A a₀) ⟶ restriction P A a₀ ⋙ maySection P A a₀ where
  app a := gammaHom a
  naturality a b f := by
    refine MayObj.hom_ext fun S => ArrowCat.hom_ext ?_
    change P.comp ((f : MayObj.Hom a b).app S : ArrowCat.Hom _ _ _).val
      ((gammaApp b S : _ ⟶ _) : ArrowCat.Hom _ _ _).val _ =
      P.comp ((gammaApp a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val
        (mapVal (fun s => (f : MayObj.Hom a b).app (single s)) (ordList S)) _
    refine (ArrowCat.comp_congr P.toArrowCat (app_val_congr f (ofList_ordList S).symm)
      (gammaApp_val b S) _).trans ?_
    refine (itVal_natural a f (ordList S) (ordList_nodup S) _ (by simp)).trans ?_
    exact ArrowCat.comp_congr P.toArrowCat (gammaApp_val a S).symm rfl _

lemma isIso_gammaApp (S : RigidSubset A a₀) : IsIso (gammaApp a S) := by
  have := isIso_itHom a (ordList S) (ordList_nodup S)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance this

instance isIso_gamma : IsIso (gamma P A a₀) := by
  have : ∀ a, IsIso ((gamma P A a₀).app a) := fun a =>
    MayObj.isIso_of_app a _ fun S => isIso_gammaApp a S
  exact NatIso.isIso_of_isIso_app _

variable (P A a₀) in
/-- **May's product equivalence.** Restriction to singletons is an equivalence
`𝒜(A) ≌ 𝒜^{A \ a₀}` with inverse the ordered-tensor section `J`, unit the iterated forward
comparisons `γ` and counit the identity `PJ = 1`. -/
noncomputable def mayEquivalence : MayObj P A a₀ ≌ ({s : A // s ≠ a₀} → P.Obj) :=
  CategoryTheory.Equivalence.mk (restriction P A a₀) (maySection P A a₀) (asIso (gamma P A a₀))
    (eqToIso maySection_comp_restriction)

end Gamma

end StableAdams.SectionedFibrationClassification

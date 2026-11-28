module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Hammock mapping objects along faithful, injective-on-objects functors

For a relative functor `F : (C, W) → (D, W')` which is faithful and injective on objects:

* `chainMap_injective`, `colMap_injective`, `mapPath_injective`: `F` acts injectively on vertical
  chains, on columns and on words;
* `isId_of_isId_colMap`, `hasRedex_of_mapPath`: `F` reflects identity columns and redexes, so
  `wordMap` preserves reduced words (`isReduced_wordMap`) and `RWord.map` is computed without
  renormalization (`RWord.map_val_eq`);
* `mono_homMap`: `H(F) : H(C,W)(X,Y) ⟶ H(D,W')(FX,FY)` is a monomorphism of simplicial sets;
* `exists_lift_path`, `exists_RWord_map_eq`: a reduced word of `D` whose chains and columns all
  satisfy liftable predicates is the image of a reduced word of `C`.
-/

open CategoryTheory Quiver

universe v u w₁ w₂ v₁ v₂

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.HEmb

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

/-! ### Generic quiver path lemmas -/

section QuiverPaths

variable {V : Type w₁} [Quiver.{v₁} V] {V' : Type w₂} [Quiver.{v₂} V']

lemma mapPath_length (φ : V ⥤q V') {a : V} : ∀ {b : V} (p : Path a b),
    (φ.mapPath p).length = p.length
  | _, Path.nil => rfl
  | _, Path.cons p _ => congrArg Nat.succ (mapPath_length φ p)

/-- A prefunctor injective on objects and on arrows is injective on paths. -/
lemma mapPath_injective (φ : V ⥤q V') (hobj : Function.Injective φ.obj)
    (hmap : ∀ {a b : V} (e e' : a ⟶ b), φ.map e = φ.map e' → e = e') {a : V} :
    ∀ {b : V} (p p' : Path a b), φ.mapPath p = φ.mapPath p' → p = p'
  | _, Path.nil, Path.nil, _ => rfl
  | _, Path.nil, Path.cons p' e', h => by
    have := congrArg Path.length h
    rw [mapPath_length, mapPath_length] at this
    simp at this
  | _, Path.cons p e, Path.nil, h => by
    have := congrArg Path.length h
    rw [mapPath_length, mapPath_length] at this
    simp at this
  | _, Path.cons (b := b₁) p e, Path.cons (b := b₂) p' e', h => by
    simp only [Prefunctor.mapPath_cons] at h
    have hb : b₁ = b₂ := hobj (Path.obj_eq_of_cons_eq_cons h)
    subst hb
    have hp : φ.mapPath p = φ.mapPath p' := eq_of_heq (Path.heq_of_cons_eq_cons h)
    have he : φ.map e = φ.map e' := eq_of_heq (Path.hom_heq_of_cons_eq_cons h)
    rw [mapPath_injective φ hobj hmap p p' hp, hmap e e' he]

/-- Every arrow of a path satisfies `Q` and every vertex after the first satisfies `P`. -/
def AllIn (P : V → Prop) (Q : ∀ {x y : V}, (x ⟶ y) → Prop) {a : V} : ∀ {b : V}, Path a b → Prop
  | _, Path.nil => True
  | b, Path.cons p e => AllIn P Q p ∧ Q e ∧ P b

@[simp] lemma allIn_nil (P : V → Prop) (Q : ∀ {x y : V}, (x ⟶ y) → Prop) {a : V} :
    AllIn P Q (Path.nil : Path a a) ↔ True := Iff.rfl

@[simp] lemma allIn_cons (P : V → Prop) (Q : ∀ {x y : V}, (x ⟶ y) → Prop) {a b c : V}
    (p : Path a b) (e : b ⟶ c) : AllIn P Q (p.cons e) ↔ AllIn P Q p ∧ Q e ∧ P c := Iff.rfl

lemma allIn_mono {P P' : V → Prop} {Q Q' : ∀ {x y : V}, (x ⟶ y) → Prop}
    (hP : ∀ x, P x → P' x) (hQ : ∀ {x y : V} (e : x ⟶ y), Q e → Q' e) :
    ∀ {a b : V} (p : Path a b), AllIn P Q p → AllIn P' Q' p
  | _, _, Path.nil, _ => (allIn_nil _ _).2 trivial
  | _, _, Path.cons p e, h => by
    rw [allIn_cons] at h ⊢
    exact ⟨allIn_mono hP hQ p h.1, hQ e h.2.1, hP _ h.2.2⟩

lemma allIn_cast {P : V → Prop} {Q : ∀ {x y : V}, (x ⟶ y) → Prop} {a b a' b' : V}
    (ha : a = a') (hb : b = b') (p : Path a b) : AllIn P Q (p.cast ha hb) ↔ AllIn P Q p := by
  subst ha hb; rfl

lemma allIn_mapPath (φ : V ⥤q V') {P : V' → Prop} {Q : ∀ {x y : V'}, (x ⟶ y) → Prop}
    (hP : ∀ x, P (φ.obj x)) (hQ : ∀ {x y : V} (e : x ⟶ y), Q (φ.map e)) :
    ∀ {a b : V} (p : Path a b), AllIn P Q (φ.mapPath p)
  | _, _, Path.nil => (allIn_nil _ _).2 trivial
  | _, _, Path.cons p e => by
    rw [Prefunctor.mapPath_cons, allIn_cons]
    exact ⟨allIn_mapPath φ hP hQ p, hQ e, hP _⟩

/-- **Path lifting.** If every vertex satisfying `P` and every arrow between image vertices
satisfying `Q` has a preimage, every path from an image vertex all of whose arrows and vertices
satisfy `Q`, `P` is the image of a path. -/
lemma exists_lift_path (φ : V ⥤q V') (P : V' → Prop) (Q : ∀ {x y : V'}, (x ⟶ y) → Prop)
    (hobj : ∀ y, P y → ∃ x, φ.obj x = y)
    (hmap : ∀ {a b : V} (e : φ.obj a ⟶ φ.obj b), Q e → ∃ e', φ.map e' = e) {a : V} :
    ∀ {y : V'} (p : Path (φ.obj a) y), AllIn P Q p →
      ∃ (b : V) (p₀ : Path a b) (h : φ.obj b = y), (φ.mapPath p₀).cast rfl h = p
  | _, Path.nil, _ => ⟨a, Path.nil, rfl, rfl⟩
  | _, Path.cons p e, h => by
    rw [allIn_cons] at h
    obtain ⟨b, p₀, hb, hp⟩ := exists_lift_path φ P Q hobj hmap p h.1
    subst hb
    subst hp
    obtain ⟨c, rfl⟩ := hobj _ h.2.2
    obtain ⟨e', rfl⟩ := hmap e h.2.1
    exact ⟨c, p₀.cons e', rfl, rfl⟩

end QuiverPaths

/-! ### Faithful, injective-on-objects relative functors -/

section Embedding

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
  {D : Type u} [Category.{v} D] {W' : MorphismProperty D}
  (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) [F.Faithful] (hobj : Function.Injective F.obj)
  {q : ℕ}

include hobj in
lemma comp_injective {J : Type*} [Category J] {G G' : J ⥤ C} (h : G ⋙ F = G' ⋙ F) : G = G' :=
  CategoryTheory.Functor.ext (fun X => hobj (Functor.congr_obj h X)) (fun X Y f =>
    F.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h f))

include hobj in
lemma chainMap_injective {c c' : VChain W q} (h : chainMap F hF c = chainMap F hF c') : c = c' :=
  VChain.ext (comp_injective F hobj (congrArg VChain.F h))

omit [F.Faithful] in
lemma whiskerRight_injective [F.Faithful] {J : Type*} [Category J] {G G' : J ⥤ C} {α α' : G ⟶ G'}
    (h : Functor.whiskerRight α F = Functor.whiskerRight α' F) : α = α' :=
  NatTrans.ext (funext fun i => F.map_injective (congrArg (fun β => NatTrans.app β i) h))

lemma colMap_injective {c d : VChain W q} (e e' : Column c d)
    (h : colMap F hF e = colMap F hF e') : e = e' := by
  cases e with
  | fwd α =>
    cases e' with
    | fwd α' =>
      injection h with h
      rw [whiskerRight_injective F h]
    | bwd β' hβ' => simp [colMap] at h
  | bwd β hβ =>
    cases e' with
    | fwd α' => simp [colMap] at h
    | bwd β' hβ' =>
      injection h with h
      obtain rfl := whiskerRight_injective F h
      rfl

include hobj in
lemma mapQ_mapPath_injective {a b : VChain W q} (p p' : Path a b)
    (h : (mapQ F hF).mapPath p = (mapQ F hF).mapPath p') : p = p' :=
  mapPath_injective (mapQ F hF) (fun _ _ h => chainMap_injective F hF hobj h)
    (fun e e' h => colMap_injective F hF e e' h) p p' h

omit [F.Faithful] in
lemma eq_id_of_isId_fwd {X : VChain W' q} {β : X.F ⟶ X.F} (h : IsId (Column.fwd β : Column X X)) :
    β = 𝟙 _ := by
  cases h; rfl

omit [F.Faithful] in
lemma eq_id_of_isId_bwd {X : VChain W' q} {β : X.F ⟶ X.F} {hβ : ∀ i, W' (β.app i)}
    (h : IsId (Column.bwd β hβ : Column X X)) : β = 𝟙 _ := by
  cases h; rfl

include hobj in
/-- A faithful, injective-on-objects functor reflects identity columns. -/
lemma isId_of_isId_colMap {c d : VChain W q} (e : Column c d) (h : IsId (colMap F hF e)) :
    IsId e := by
  have hcd : c = d := chainMap_injective F hF hobj (isId_eq h)
  subst hcd
  cases e with
  | fwd α =>
    have h1 : Functor.whiskerRight α F = Functor.whiskerRight (𝟙 c.F) F :=
      (eq_id_of_isId_fwd h).trans (Functor.whiskerRight_id' _).symm
    obtain rfl := whiskerRight_injective F h1
    exact IsId.fwd c
  | bwd β hβ =>
    have h1 : Functor.whiskerRight β F = Functor.whiskerRight (𝟙 c.F) F :=
      (eq_id_of_isId_bwd h).trans (Functor.whiskerRight_id' _).symm
    obtain rfl := whiskerRight_injective F h1
    exact IsId.bwd c hβ

omit [F.Faithful] in
lemma isFwd_colMap {c d : VChain W q} (e : Column c d) : (colMap F hF e).IsFwd = e.IsFwd := by
  cases e <;> rfl

include hobj in
/-- A faithful, injective-on-objects functor reflects redexes. -/
lemma hasRedex_of_mapPath : ∀ {a b : VChain W q} (p : Path a b),
    HasRedex ((mapQ F hF).mapPath p) → HasRedex p
  | _, _, Path.nil, h => by simp [HasRedex] at h
  | _, _, Path.cons Path.nil e, h => by
    simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil, HasRedex] at h
    simp only [HasRedex]
    exact isId_of_isId_colMap F hF hobj e h
  | _, _, Path.cons (Path.cons p e₀) e, h => by
    simp only [Prefunctor.mapPath_cons, HasRedex] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (hasRedex_of_mapPath (p.cons e₀) (by simpa only [Prefunctor.mapPath_cons] using h))
    · exact Or.inr (Or.inl (isId_of_isId_colMap F hF hobj e h))
    · refine Or.inr (Or.inr ?_)
      change (colMap F hF e₀).IsFwd = (colMap F hF e).IsFwd at h
      rw [isFwd_colMap, isFwd_colMap] at h
      exact h

variable [W.IsMultiplicative] [W'.IsMultiplicative]

include hobj in
/-- `wordMap` preserves reduced words. -/
lemma isReduced_wordMap {X Y : C} {w : HammockWord (W := W) q X Y} (hw : IsReduced w) :
    IsReduced (wordMap F hF w) := by
  have key : ∀ {a b a' b' : VChain W' q} (ha : a = a') (hb : b = b') (p : Path a b),
      IsReduced p → IsReduced (p.cast ha hb) := by
    intro a b a' b' ha hb p hp; subst ha hb; exact hp
  unfold wordMap
  refine key _ _ _ ((RelativeCategoryHammocks.Hammock.isReduced_iff _).2 ?_)
  exact fun h => (RelativeCategoryHammocks.Hammock.isReduced_iff w).1 hw (hasRedex_of_mapPath F hF hobj w h)

include hobj in
lemma RWord.map_val_eq {X Y : C} (w : RWord W q X Y) :
    (RWord.map F hF w).1 = wordMap F hF w.1 :=
  norm_of_isReduced (isReduced_wordMap F hF hobj w.2)

include hobj in
lemma wordMap_injective {X Y : C} (w w' : HammockWord (W := W) q X Y)
    (h : wordMap F hF w = wordMap F hF w') : w = w' := by
  unfold wordMap at h
  have h' : (mapQ F hF).mapPath w = (mapQ F hF).mapPath w' := by
    apply eq_of_heq
    exact ((Path.cast_heq _ _ _).symm.trans (heq_of_eq h)).trans (Path.cast_heq _ _ _)
  exact mapQ_mapPath_injective F hF hobj w w' h'

include hobj in
lemma RWord.map_injective {X Y : C} (w w' : RWord W q X Y)
    (h : RWord.map F hF w = RWord.map F hF w') : w = w' := by
  apply Subtype.ext
  apply wordMap_injective F hF hobj
  rw [← RWord.map_val_eq F hF hobj, ← RWord.map_val_eq F hF hobj, h]

include hobj in
/-- **`H(F)` is a monomorphism** for a faithful, injective-on-objects relative functor. -/
theorem mono_homMap (X Y : C) : Mono (homMap F hF X Y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro w w' h
  exact RWord.map_injective F hF hobj (q := n.unop.len) w w' h

include hobj in
/-- **Words with liftable data are images.** If every chain of `D` satisfying `P` and every
column between image chains satisfying `Q` has a preimage, a reduced word all of whose chains and
columns satisfy `P`, `Q` is `RWord.map` of a reduced word of `C`. -/
theorem exists_RWord_map_eq {X Y : C} (P : VChain W' q → Prop)
    (Q : ∀ {x y : VChain W' q}, (x ⟶ y) → Prop)
    (hP : ∀ c, P c → ∃ c₀, chainMap F hF c₀ = c)
    (hQ : ∀ {a b : VChain W q} (e : Column (chainMap F hF a) (chainMap F hF b)), Q e →
      ∃ e₀, colMap F hF e₀ = e)
    (w : RWord W' q (F.obj X) (F.obj Y)) (hw : AllIn P Q w.1) :
    ∃ w₀ : RWord W q X Y, RWord.map F hF w₀ = w := by
  have hX := chainMap_const (q := q) F hF X
  have hY := chainMap_const (q := q) F hF Y
  obtain ⟨b, p₀, hb, hp⟩ := exists_lift_path (mapQ F hF) P Q hP (fun e he => hQ e he)
    (w.1.cast hX.symm rfl) ((allIn_cast _ _ _).2 hw)
  have hb' : b = VChain.const q Y := chainMap_injective F hF hobj (hb.trans hY.symm)
  subst hb'
  refine ⟨⟨norm p₀, norm_isReduced _⟩, Subtype.ext ?_⟩
  change norm (wordMap F hF (norm p₀)) = w.1
  rw [norm_map_norm]
  have : wordMap F hF p₀ = w.1 := by
    unfold wordMap
    apply eq_of_heq
    refine (Path.cast_heq _ _ _).trans ?_
    refine ((Path.cast_heq _ _ _).symm.trans (heq_of_eq hp)).trans ?_
    exact Path.cast_heq _ _ _
  rw [this]
  exact norm_of_isReduced w.2

include hobj in
/-- Images of reduced words have all their chains and columns in the image. -/
theorem allIn_RWord_map {X Y : C} (P : VChain W' q → Prop)
    (Q : ∀ {x y : VChain W' q}, (x ⟶ y) → Prop)
    (hP : ∀ c, P (chainMap F hF c)) (hQ : ∀ {a b : VChain W q} (e : Column a b), Q (colMap F hF e))
    (w : RWord W q X Y) : AllIn P Q (RWord.map F hF w).1 := by
  rw [RWord.map_val_eq F hF hobj]
  unfold wordMap
  exact (allIn_cast _ _ _).2 (allIn_mapPath (mapQ F hF) hP (fun e => hQ e) w.1)

end Embedding

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.HEmb

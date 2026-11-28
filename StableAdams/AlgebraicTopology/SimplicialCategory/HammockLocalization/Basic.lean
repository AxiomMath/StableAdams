module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Hammock data of a relative category

* A relative category `(C, W)`: a category `C : Type u` with `[Category.{v} C]` and a wide
  subcategory `W` closed under composition, i.e. `W : MorphismProperty C` with
  `[W.IsMultiplicative]` (contains the identities, stable under composition).
* `VChain W q`: a vertical object of width `q`, a chain `A₀ → ⋯ → A_q` (functor
  `Fin (q+1) ⥤ C`, vertical arrows point down `i → j` for `i ≤ j`) all of whose arrows are in `W`.
* `Column F G`: a forward column (a natural transformation `F ⟶ G`, arbitrary components) or a
  backward column (a natural transformation `G ⟶ F` with components in `W`).
* `HammockWord W q X Y`: a finite signed composable word of columns from the constant chain `X` to
  the constant chain `Y` (a `Quiver.Path`); the length-zero word exists exactly when `X = Y`.
* `Step`: the reductions (compose two adjacent columns of the same direction; delete an identity
  column); `IsReduced`: no reduction applies, characterised by `isReduced_iff`.
* `VChain.restrict`, `restrictQ`, `HammockWord.restrict`: restriction along ordinal maps
  `[p] → [q]`, composing vertical arrows over skipped rows (`VChain.restrict_map_succ`);
  functorial (`restrict_id`, `restrict_comp`), so the words form a simplicial set, compatible
  with concatenation (`restrict_concat`); reductions are compatible with concatenation (`Step.concat_left/right`).

The normalized simplicial category `H(C,W)` is not constructed here (in particular not as a quotient in which marked arrows are inverted).
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- A vertical object of width `q`: a chain `A₀ → ⋯ → A_q` in `W`. -/
@[ext]
structure VChain (q : ℕ) where
  /-- The chain, a functor from the ordinal `[q]`. -/
  F : Fin (q + 1) ⥤ C
  /-- Every vertical arrow lies in `W`. -/
  mem : ∀ {i j : Fin (q + 1)} (h : i ⟶ j), W (F.map h)

variable {W}

namespace VChain

/-- The constant chain at `X`; all its vertical arrows are identities. -/
def const [W.ContainsIdentities] (q : ℕ) (X : C) : VChain W q where
  F := (Functor.const _).obj X
  mem _ := W.id_mem X

@[simp]
lemma const_map [W.ContainsIdentities] (q : ℕ) (X : C) {i j : Fin (q + 1)} (h : i ⟶ j) :
    (const (W := W) q X).F.map h = 𝟙 X := rfl

lemma const_injective [W.ContainsIdentities] (q : ℕ) {X Y : C}
    (h : const (W := W) q X = const q Y) : X = Y :=
  congrArg (fun c : VChain W q => c.F.obj 0) h

/-- Restriction of a vertical chain along an ordinal map `θ : [p] → [q]`. -/
def restrict {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (F : VChain W q) :
    VChain W p where
  F := θ.toOrderHom.monotone.functor ⋙ F.F
  mem _ := F.mem _

@[simp]
lemma restrict_obj {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (F : VChain W q)
    (i : Fin (p + 1)) : (F.restrict θ).F.obj i = F.F.obj (θ.toOrderHom i) := rfl

/-- When `θ` skips rows, the restricted vertical arrow is the composite of the skipped arrows
(it is the arrow `θ i → θ (i+1)` of the chain, which is the composite of the unit steps). -/
lemma restrict_map_succ {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (F : VChain W q) (i : Fin (p + 1)) (j : Fin (p + 1)) (hij : i ≤ j) :
    (F.restrict θ).F.map (homOfLE hij) =
      F.F.map (homOfLE (θ.toOrderHom.monotone hij)) := rfl

lemma restrict_const [W.ContainsIdentities] {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : C) :
    (const (W := W) q X).restrict θ = const p X := rfl

lemma restrict_id {q : ℕ} (F : VChain W q) : F.restrict (𝟙 (SimplexCategory.mk q)) = F := rfl

lemma restrict_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) (F : VChain W r) :
    F.restrict (θ ≫ θ') = (F.restrict θ').restrict θ := rfl

end VChain

/-- A column between vertical objects of width `q`: forward (any natural transformation `F ⟶ G`)
or backward (a natural transformation `G ⟶ F`, the opposite horizontal direction, with all
components in `W`). -/
inductive Column {q : ℕ} (F G : VChain W q) : Type (max u v)
  /-- A forward column. -/
  | fwd (α : F.F ⟶ G.F) : Column F G
  /-- A backward column, with components in `W`. -/
  | bwd (β : G.F ⟶ F.F) (hβ : ∀ i, W (β.app i)) : Column F G

namespace Column

variable {q : ℕ}

/-- The direction of a column (`true` = forward). -/
def IsFwd {F G : VChain W q} : Column F G → Bool
  | fwd _ => true
  | bwd _ _ => false

/-- A column all of whose components are identities. -/
inductive IsId : ∀ {F G : VChain W q}, Column F G → Prop
  | fwd (F : VChain W q) : IsId (Column.fwd (𝟙 F.F) : Column F F)
  | bwd (F : VChain W q) (h : ∀ i, W ((𝟙 F.F : F.F ⟶ F.F).app i)) :
      IsId (Column.bwd (𝟙 F.F) h : Column F F)

/-- Two adjacent columns of the same direction. -/
def SameDir {F G H : VChain W q} (e : Column F G) (e' : Column G H) : Prop :=
  e.IsFwd = e'.IsFwd

variable [W.IsStableUnderComposition]

/-- The composite of two adjacent columns of the same direction. -/
def compFwd {F G H : VChain W q} (α : F.F ⟶ G.F) (α' : G.F ⟶ H.F) : Column F H := fwd (α ≫ α')

/-- The composite of two adjacent backward columns (`F ← G ← H`). -/
def compBwd {F G H : VChain W q} (β : G.F ⟶ F.F) (hβ : ∀ i, W (β.app i)) (β' : H.F ⟶ G.F)
    (hβ' : ∀ i, W (β'.app i)) : Column F H :=
  bwd (β' ≫ β) (fun i => by simpa using W.comp_mem _ _ (hβ' i) (hβ i))

end Column

instance (q : ℕ) : Quiver (VChain W q) where
  Hom F G := Column F G

/-- A width-`q` hammock word from `X` to `Y`: a finite signed composable word of columns from the
constant chain `X` to the constant chain `Y`. -/
abbrev HammockWord [W.ContainsIdentities] (q : ℕ) (X Y : C) : Type (max u v) :=
  Quiver.Path (VChain.const (W := W) q X) (VChain.const q Y)

/-- Concatenation of words, joined at their constant endpoint. -/
def HammockWord.concat [W.ContainsIdentities] {q : ℕ} {X Y Z : C} (w : HammockWord (W := W) q X Y)
    (w' : HammockWord (W := W) q Y Z) : HammockWord (W := W) q X Z :=
  w.comp w'

section Reduction

variable [W.IsStableUnderComposition] {q : ℕ}

open Quiver

/-- One reduction step on words (at any position). -/
inductive Step : ∀ {a b : VChain W q}, Path a b → Path a b → Prop
  | compFwd {a x y z b : VChain W q} (p : Path a x) (α : x.F ⟶ y.F) (α' : y.F ⟶ z.F)
      (r : Path z b) :
      Step (((p.cons (Column.fwd α : x ⟶ y)).cons (Column.fwd α' : y ⟶ z)).comp r)
        ((p.cons (Column.compFwd α α' : x ⟶ z)).comp r)
  | compBwd {a x y z b : VChain W q} (p : Path a x) (β : y.F ⟶ x.F) (hβ : ∀ i, W (β.app i))
      (β' : z.F ⟶ y.F) (hβ' : ∀ i, W (β'.app i)) (r : Path z b) :
      Step (((p.cons (Column.bwd β hβ : x ⟶ y)).cons (Column.bwd β' hβ' : y ⟶ z)).comp r)
        ((p.cons (Column.compBwd β hβ β' hβ' : x ⟶ z)).comp r)
  | del {a x b : VChain W q} (p : Path a x) (e : x ⟶ x) (he : Column.IsId e) (r : Path x b) :
      Step ((p.cons e).comp r) (p.comp r)

/-- A reduced word: no reduction applies. -/
def IsReduced {a b : VChain W q} (p : Path a b) : Prop := ∀ p', ¬ Step p p'

/-- The local redex predicate: some column is an identity, or two adjacent columns have the same
direction. -/
def HasRedex : ∀ {a b : VChain W q}, Path a b → Prop
  | _, _, Path.nil => False
  | _, _, Path.cons Path.nil e => Column.IsId e
  | _, _, Path.cons (Path.cons p e₀) e => HasRedex (p.cons e₀) ∨ Column.IsId e ∨ Column.SameDir e₀ e

omit [W.IsStableUnderComposition] in
lemma hasRedex_cons {a b c : VChain W q} (p : Path a b) (e : b ⟶ c) (h : HasRedex p) :
    HasRedex (p.cons e) := by
  cases p with
  | nil => simp [HasRedex] at h
  | cons p e₀ => simp only [HasRedex]; exact Or.inl h

omit [W.IsStableUnderComposition] in
lemma hasRedex_comp {a b c : VChain W q} (p : Path a b) (h : HasRedex p) :
    ∀ (r : Path b c), HasRedex (p.comp r)
  | Path.nil => h
  | Path.cons r e => hasRedex_cons _ e (hasRedex_comp p h r)

lemma Step.hasRedex {a b : VChain W q} {p p' : Path a b} (h : Step p p') : HasRedex p := by
  cases h with
  | compFwd p α α' r =>
    refine hasRedex_comp _ ?_ r
    cases p <;> simp [HasRedex, Column.SameDir, Column.IsFwd]
  | compBwd p β hβ β' hβ' r =>
    refine hasRedex_comp _ ?_ r
    cases p <;> simp [HasRedex, Column.SameDir, Column.IsFwd]
  | del p e he r =>
    refine hasRedex_comp _ ?_ r
    cases p with
    | nil => simpa [HasRedex] using he
    | cons p e₀ => simp only [HasRedex]; exact Or.inr (Or.inl he)

lemma Step.cons {a b c : VChain W q} {p p' : Path a b} (h : Step p p') (e : b ⟶ c) :
    Step (p.cons e) (p'.cons e) := by
  cases h with
  | compFwd p α α' r => exact Step.compFwd p α α' (r.cons e)
  | compBwd p β hβ β' hβ' r => exact Step.compBwd p β hβ β' hβ' (r.cons e)
  | del p e' he r => exact Step.del p e' he (r.cons e)

/-- Reductions are compatible with concatenation on the right. -/
lemma Step.concat_right {a b : VChain W q} {p p' : Path a b} (h : Step p p') :
    ∀ {c : VChain W q} (r : Path b c), Step (p.comp r) (p'.comp r)
  | _, Path.nil => h
  | _, Path.cons r e => (h.concat_right r).cons e

/-- Reductions are compatible with concatenation on the left. -/
lemma Step.concat_left {b c : VChain W q} {p p' : Path b c} (h : Step p p') {a : VChain W q}
    (l : Path a b) : Step (l.comp p) (l.comp p') := by
  cases h with
  | compFwd p α α' r =>
    simpa only [← Path.comp_cons, Path.comp_assoc] using Step.compFwd (l.comp p) α α' r
  | compBwd p β hβ β' hβ' r =>
    simpa only [← Path.comp_cons, Path.comp_assoc] using Step.compBwd (l.comp p) β hβ β' hβ' r
  | del p e he r =>
    simpa only [← Path.comp_cons, Path.comp_assoc] using Step.del (l.comp p) e he r

omit [W.IsStableUnderComposition] in
private lemma Column.sameDir_cases {x y z : VChain W q} (e : x ⟶ y) (e' : y ⟶ z)
    (h : Column.SameDir e e') :
    (∃ α α', e = Column.fwd α ∧ e' = Column.fwd α') ∨
      (∃ β hβ β' hβ', e = Column.bwd β hβ ∧ e' = Column.bwd β' hβ') := by
  cases e with
  | fwd α =>
    cases e' with
    | fwd α' => exact Or.inl ⟨α, α', rfl, rfl⟩
    | bwd β' hβ' => exact absurd h (by simp [Column.SameDir, Column.IsFwd])
  | bwd β hβ =>
    cases e' with
    | fwd α' => exact absurd h (by simp [Column.SameDir, Column.IsFwd])
    | bwd β' hβ' => exact Or.inr ⟨β, hβ, β', hβ', rfl, rfl⟩

lemma exists_step_of_hasRedex : ∀ {a b : VChain W q} (p : Path a b), HasRedex p → ∃ p', Step p p'
  | _, _, Path.nil, h => by simp [HasRedex] at h
  | _, _, Path.cons Path.nil e, h => by
    simp only [HasRedex] at h
    cases h with
    | fwd => exact ⟨Path.nil, Step.del Path.nil _ (Column.IsId.fwd _) Path.nil⟩
    | bwd hF => exact ⟨Path.nil, Step.del Path.nil _ (Column.IsId.bwd _ hF) Path.nil⟩
  | _, _, Path.cons (Path.cons p e₀) e, h => by
    simp only [HasRedex] at h
    rcases h with h | h | h
    · obtain ⟨p', hp'⟩ := exists_step_of_hasRedex _ h
      exact ⟨p'.cons e, hp'.cons e⟩
    · cases h with
      | fwd => exact ⟨p.cons e₀, Step.del (p.cons e₀) _ (Column.IsId.fwd _) Path.nil⟩
      | bwd hF => exact ⟨p.cons e₀, Step.del (p.cons e₀) _ (Column.IsId.bwd _ hF) Path.nil⟩
    · rcases Column.sameDir_cases e₀ e h with ⟨α, α', rfl, rfl⟩ | ⟨β, hβ, β', hβ', rfl, rfl⟩
      · exact ⟨_, Step.compFwd p α α' Path.nil⟩
      · exact ⟨_, Step.compBwd p β hβ β' hβ' Path.nil⟩

/-- A word is reduced iff no column is an identity and no two adjacent columns have the same
direction. -/
theorem isReduced_iff {a b : VChain W q} (p : Path a b) : IsReduced p ↔ ¬ HasRedex p :=
  ⟨fun h hr => by obtain ⟨p', hp'⟩ := exists_step_of_hasRedex p hr; exact h p' hp',
    fun h p' hp' => h hp'.hasRedex⟩

end Reduction

section Restriction

open Quiver

/-- Restriction of columns along an ordinal map. -/
def Column.restrict {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {F G : VChain W q} : Column F G → Column (F.restrict θ) (G.restrict θ)
  | fwd α => fwd (Functor.whiskerLeft _ α)
  | bwd β hβ => bwd (Functor.whiskerLeft _ β) (fun _ => hβ _)

/-- Restriction along an ordinal map, as a prefunctor of column quivers. -/
def restrictQ {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    VChain W q ⥤q VChain W p where
  obj F := F.restrict θ
  map e := Column.restrict θ e

/-- Restriction of hammock words along an ordinal map `[p] → [q]`. -/
def HammockWord.restrict [W.ContainsIdentities] {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C} (w : HammockWord (W := W) q X Y) :
    HammockWord (W := W) p X Y :=
  (restrictQ θ).mapPath w

lemma restrictQ_mapPath_id {q : ℕ} {a b : VChain W q} :
    ∀ (w : Path a b), (restrictQ (𝟙 (SimplexCategory.mk q))).mapPath w = w
  | Path.nil => rfl
  | Path.cons w e => by
    rw [Prefunctor.mapPath_cons, restrictQ_mapPath_id w]
    cases e <;> rfl

lemma restrictQ_mapPath_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {a b : VChain W r} :
    ∀ (w : Path a b), (restrictQ (θ ≫ θ')).mapPath w =
      (restrictQ θ).mapPath ((restrictQ θ').mapPath w)
  | Path.nil => rfl
  | Path.cons w e => by
    rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons, Prefunctor.mapPath_cons,
      restrictQ_mapPath_comp θ θ' w]
    cases e <;> rfl

lemma HammockWord.restrict_id [W.ContainsIdentities] {q : ℕ} {X Y : C}
    (w : HammockWord (W := W) q X Y) : w.restrict (𝟙 (SimplexCategory.mk q)) = w :=
  restrictQ_mapPath_id w

lemma HammockWord.restrict_comp [W.ContainsIdentities] {p q r : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {X Y : C}
    (w : HammockWord (W := W) r X Y) :
    w.restrict (θ ≫ θ') = (w.restrict θ').restrict θ :=
  restrictQ_mapPath_comp θ θ' w

/-- Restriction commutes with concatenation. -/
lemma HammockWord.restrict_concat [W.ContainsIdentities] {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y Z : C}
    (w : HammockWord (W := W) q X Y) (w' : HammockWord (W := W) q Y Z) :
    (w.concat w').restrict θ = (w.restrict θ).concat (w'.restrict θ) :=
  Prefunctor.mapPath_comp _ w w'

end Restriction

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock

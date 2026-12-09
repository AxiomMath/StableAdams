module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Basic
public import Mathlib.Combinatorics.Quiver.Cast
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

@[expose] public section

/-!
# Normalization of hammock words

Built on `StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock`. The normal form
`norm p` of a signed word `p` is computed by a stack algorithm (`push`): columns are appended one
at a time to an already reduced word, an identity column is dropped, and a column of the same
direction as the last one is composed with it (and dropped if the composite is an identity).

* `norm_isReduced`, `reflTransGen_norm`: `norm p` is reduced and `p` reduces to it;
* `norm_eq_of_step`, `norm_eq_of_reflTransGen`: a reduction anywhere does not change the normal
  form (confluence);
* `norm_of_isReduced`: a reduced word is its own normal form;
* `norm_comp_norm_left`, `norm_comp_norm_right`: `R(R u v) = R(u v) = R(u R v)`;
* `step_restrict`, `norm_restrict_norm`: `R θ* R = R θ*`.
-/

open CategoryTheory Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {q : ℕ}

lemma isId_eq {x y : VChain W q} {e : Column x y} (h : IsId e) : x = y := by
  cases h <;> rfl

variable [W.IsStableUnderComposition]

/-- The composite of two adjacent columns of the same direction. -/
def merge : {x y z : VChain W q} → (e : Column x y) → (e' : Column y z) → SameDir e e' →
    Column x z
  | _, _, _, fwd α, fwd α', _ => compFwd α α'
  | _, _, _, bwd β hβ, bwd β' hβ', _ => compBwd β hβ β' hβ'
  | _, _, _, fwd _, bwd _ _, h => absurd h (by simp [SameDir, IsFwd])
  | _, _, _, bwd _ _, fwd _, h => absurd h (by simp [SameDir, IsFwd])

lemma isFwd_merge {x y z : VChain W q} (e : Column x y) (e' : Column y z) (h : SameDir e e') :
    (merge e e' h).IsFwd = e.IsFwd := by
  cases e <;> cases e' <;> first | rfl | exact Bool.noConfusion h

lemma merge_assoc {w x y z : VChain W q} (e₁ : Column w x) (e₂ : Column x y) (e₃ : Column y z)
    (h₁₂ : SameDir e₁ e₂) (h₂₃ : SameDir e₂ e₃) (h : SameDir (merge e₁ e₂ h₁₂) e₃)
    (h' : SameDir e₁ (merge e₂ e₃ h₂₃)) :
    merge (merge e₁ e₂ h₁₂) e₃ h = merge e₁ (merge e₂ e₃ h₂₃) h' := by
  cases e₁ <;> cases e₂ <;> cases e₃ <;>
    first
    | exact Bool.noConfusion h₁₂
    | exact Bool.noConfusion h₂₃
    | (simp only [merge, compFwd, compBwd, Category.assoc])

lemma merge_id_left {x y : VChain W q} (e₀ : Column x x) (he : IsId e₀) (e : Column x y)
    (h : SameDir e₀ e) : merge e₀ e h = e := by
  cases he <;> cases e <;>
    first
    | exact Bool.noConfusion h
    | (simp only [merge, compFwd, compBwd, Category.id_comp, Category.comp_id])

lemma merge_id_right {x y : VChain W q} (e : Column x y) (e₀ : Column y y) (he : IsId e₀)
    (h : SameDir e e₀) : merge e e₀ h = e := by
  cases he <;> cases e <;>
    first
    | exact Bool.noConfusion h
    | (simp only [merge, compFwd, compBwd, Category.id_comp, Category.comp_id])

/-- `p` has no last column of the same direction as `e`. -/
def LastNotSame : {a x z : VChain W q} → Path a x → Column x z → Prop
  | _, _, _, Path.nil, _ => True
  | _, _, _, Path.cons _ e₀, e => ¬ SameDir e₀ e

open Classical in
/-- Appending a non-identity column to a reduced word. -/
noncomputable def pushNE : {a x z : VChain W q} → Path a x → Column x z → Path a z
  | _, _, _, Path.nil, e => Path.nil.cons e
  | _, _, _, Path.cons p e₀, e =>
    if hs : SameDir e₀ e then
      (if hc : IsId (merge e₀ e hs) then p.cast rfl (isId_eq hc) else p.cons (merge e₀ e hs))
    else (p.cons e₀).cons e

open Classical in
/-- **Appending a column to a reduced word**, followed by the forced reductions. -/
noncomputable def push {a x z : VChain W q} (p : Path a x) (e : Column x z) : Path a z :=
  if h : IsId e then p.cast rfl (isId_eq h) else pushNE p e

lemma push_of_isId {a x z : VChain W q} (p : Path a x) {e : Column x z} (h : IsId e) :
    push p e = p.cast rfl (isId_eq h) := by simp only [push, h, ↓reduceDIte]

lemma push_of_not_isId {a x z : VChain W q} (p : Path a x) {e : Column x z} (h : ¬ IsId e) :
    push p e = pushNE p e := by simp only [push, h, ↓reduceDIte]

lemma push_id {a x : VChain W q} (p : Path a x) {e : Column x x} (h : IsId e) :
    push p e = p := by rw [push_of_isId p h, Quiver.Path.cast_rfl_rfl]

lemma pushNE_of_lastNotSame {a x z : VChain W q} (p : Path a x) (e : Column x z)
    (h : LastNotSame p e) : pushNE p e = p.cons e := by
  cases p with
  | nil => rfl
  | cons p e₀ => simp only [LastNotSame] at h; simp only [pushNE, h, ↓reduceDIte]

lemma push_of_lastNotSame {a x z : VChain W q} (p : Path a x) (e : Column x z) (he : ¬ IsId e)
    (h : LastNotSame p e) : push p e = p.cons e := by
  rw [push_of_not_isId p he, pushNE_of_lastNotSame p e h]

/-! ### Reducedness -/

omit [W.IsStableUnderComposition] in
lemma hasRedex_cons_iff {a x z : VChain W q} (p : Path a x) (e : Column x z) :
    HasRedex (p.cons e) ↔ HasRedex p ∨ IsId e ∨ ¬ LastNotSame p e := by
  cases p with
  | nil => simp [HasRedex, LastNotSame]
  | cons p e₀ => simp [HasRedex, LastNotSame]

lemma isReduced_cons_iff {a x z : VChain W q} (p : Path a x) (e : Column x z) :
    IsReduced (p.cons e) ↔ IsReduced p ∧ ¬ IsId e ∧ LastNotSame p e := by
  rw [RelativeCategoryHammocks.Hammock.isReduced_iff, RelativeCategoryHammocks.Hammock.isReduced_iff, hasRedex_cons_iff]
  tauto

lemma isReduced_nil {a : VChain W q} : IsReduced (Path.nil : Path a a) := by
  rw [RelativeCategoryHammocks.Hammock.isReduced_iff]; simp [HasRedex]

omit [W.IsStableUnderComposition] in
lemma lastNotSame_congr {a x z z' : VChain W q} (p : Path a x) (e : Column x z) (e' : Column x z')
    (h : e.IsFwd = e'.IsFwd) : LastNotSame p e ↔ LastNotSame p e' := by
  cases p with
  | nil => simp [LastNotSame]
  | cons p e₀ => simp [LastNotSame, SameDir, h]

lemma isReduced_cast_isId {a x z : VChain W q} (p : Path a x) {c : Column x z} (hc : IsId c)
    (hp : IsReduced p) : IsReduced (p.cast rfl (isId_eq hc)) := by
  cases hc <;> simpa using hp

lemma rtg_cast_isId {a x z : VChain W q} {s : Path a z} (p : Path a x) {c : Column x z}
    (hc : IsId c) (h : Relation.ReflTransGen Step s (p.cons c)) :
    Relation.ReflTransGen Step s (p.cast rfl (isId_eq hc)) := by
  cases hc <;>
  · rw [Quiver.Path.cast_rfl_rfl]
    exact h.tail (Step.del p _ (by constructor) Quiver.Path.nil)

lemma isReduced_push {a x z : VChain W q} {p : Path a x} (hp : IsReduced p) (e : Column x z) :
    IsReduced (push p e) := by
  by_cases he : IsId e
  · cases he <;> · rw [push_id _ (by constructor)]; exact hp
  rw [push_of_not_isId p he]
  cases p with
  | nil => exact (isReduced_cons_iff _ _).2 ⟨isReduced_nil, he, trivial⟩
  | cons p e₀ =>
    obtain ⟨hp', he₀, hl⟩ := (isReduced_cons_iff _ _).1 hp
    simp only [pushNE]
    split_ifs with hs hc
    · exact isReduced_cast_isId p hc hp'
    · refine (isReduced_cons_iff _ _).2 ⟨hp', hc, ?_⟩
      exact (lastNotSame_congr p _ _ (isFwd_merge e₀ e hs)).2 hl
    · exact (isReduced_cons_iff _ _).2 ⟨hp, he, hs⟩

/-! ### The key identities of `push` -/

/-- Appending to a reduced word ending in `e₀` a column of the same direction. -/
lemma push_cons_same {a x y z : VChain W q} (p : Path a x) (e₀ : Column x y) (e : Column y z)
    (hs : SameDir e₀ e) (hp : IsReduced (p.cons e₀)) :
    push (p.cons e₀) e = push p (merge e₀ e hs) := by
  obtain ⟨-, he₀, hl⟩ := (isReduced_cons_iff _ _).1 hp
  by_cases he : IsId e
  · cases he <;>
    · rw [push_id _ (by constructor), merge_id_right _ _ (by constructor),
        push_of_lastNotSame _ _ he₀ hl]
  rw [push_of_not_isId _ he]
  simp only [pushNE, hs, ↓reduceDIte]
  split_ifs with hc
  · rw [push_of_isId _ hc]
  · rw [push_of_lastNotSame _ _ hc ((lastNotSame_congr p _ _ (isFwd_merge e₀ e hs)).2 hl)]

/-- **`push` absorbs a composable pair of the same direction.** -/
theorem push_push {a x : VChain W q} (p : Path a x) (hp : IsReduced p) :
    ∀ {y z : VChain W q} (e₁ : Column x y) (e₂ : Column y z) (h : SameDir e₁ e₂),
      push (push p e₁) e₂ = push p (merge e₁ e₂ h) := by
  induction p with
  | nil =>
    intro y z e₁ e₂ h
    by_cases h₁ : IsId e₁
    · cases h₁ <;> · rw [push_id _ (by constructor), merge_id_left _ (by constructor)]
    rw [push_of_lastNotSame Path.nil _ h₁ trivial]
    exact push_cons_same _ _ _ h ((isReduced_cons_iff _ _).2 ⟨isReduced_nil, h₁, trivial⟩)
  | cons p e₀ ih =>
    intro y z e₁ e₂ h
    have hp' := ((isReduced_cons_iff _ _).1 hp).1
    by_cases h₁ : IsId e₁
    · cases h₁ <;> · rw [push_id _ (by constructor), merge_id_left _ (by constructor)]
    by_cases hs : SameDir e₀ e₁
    · rw [push_cons_same p e₀ e₁ hs hp, ih hp' _ _ (by
          simpa [SameDir, isFwd_merge] using hs.trans h),
        push_cons_same p e₀ _ (by simpa [SameDir, isFwd_merge] using hs) hp, merge_assoc]
    · rw [push_of_lastNotSame (p.cons e₀) _ h₁ hs]
      exact push_cons_same _ _ _ h ((isReduced_cons_iff _ _).2 ⟨hp, h₁, hs⟩)

/-! ### The normal form -/

/-- Append a word to a reduced word, column by column. -/
noncomputable def pushPath {a b : VChain W q} (p : Path a b) :
    {c : VChain W q} → Path b c → Path a c
  | _, Path.nil => p
  | _, Path.cons r e => push (pushPath p r) e

/-- **The normal form of a word.** -/
noncomputable def norm {a b : VChain W q} (p : Path a b) : Path a b := pushPath Path.nil p

@[simp] lemma norm_nil {a : VChain W q} : norm (Path.nil : Path a a) = Path.nil := rfl

lemma norm_cons {a b c : VChain W q} (p : Path a b) (e : Column b c) :
    norm (p.cons e) = push (norm p) e := rfl

lemma isReduced_pushPath {a b : VChain W q} {p : Path a b} (hp : IsReduced p) :
    ∀ {c : VChain W q} (r : Path b c), IsReduced (pushPath p r)
  | _, Path.nil => hp
  | _, Path.cons r e => isReduced_push (isReduced_pushPath hp r) e

/-- `norm p` is reduced. -/
theorem norm_isReduced {a b : VChain W q} (p : Path a b) : IsReduced (norm p) :=
  isReduced_pushPath isReduced_nil p

lemma pushPath_comp {a b c : VChain W q} (p : Path a b) (r : Path b c) :
    ∀ {d : VChain W q} (s : Path c d), pushPath p (r.comp s) = pushPath (pushPath p r) s
  | _, Path.nil => rfl
  | _, Path.cons s e => by
    simp only [Path.comp_cons, pushPath]
    rw [pushPath_comp p r s]

lemma norm_comp {a b c : VChain W q} (p : Path a b) (r : Path b c) :
    norm (p.comp r) = pushPath (norm p) r := pushPath_comp _ _ _

/-- **A reduction anywhere does not change the normal form.** -/
theorem norm_eq_of_step {a b : VChain W q} {p p' : Path a b} (h : Step p p') :
    norm p = norm p' := by
  cases h with
  | compFwd l α α' r =>
    rw [norm_comp, norm_comp, norm_cons, norm_cons, norm_cons,
      push_push _ (norm_isReduced l) _ _ (by simp [SameDir, IsFwd])]
    rfl
  | compBwd l β hβ β' hβ' r =>
    rw [norm_comp, norm_comp, norm_cons, norm_cons, norm_cons,
      push_push _ (norm_isReduced l) _ _ (by simp [SameDir, IsFwd])]
    rfl
  | del l e he r =>
    rw [norm_comp, norm_comp, norm_cons, push_id _ he]

theorem norm_eq_of_reflTransGen {a b : VChain W q} {p p' : Path a b}
    (h : Relation.ReflTransGen Step p p') : norm p = norm p' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (norm_eq_of_step hs)

lemma reflTransGen_cons {a b c : VChain W q} {p p' : Path a b}
    (h : Relation.ReflTransGen Step p p') (e : Column b c) :
    Relation.ReflTransGen Step (p.cons e) (p'.cons e) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.cons e)

/-- Appending a column reduces to `push`. -/
lemma reflTransGen_push {a x z : VChain W q} (p : Path a x) (e : Column x z) :
    Relation.ReflTransGen Step (p.cons e) (push p e) := by
  by_cases he : IsId e
  · cases he <;>
    · rw [push_id _ (by constructor)]
      exact .single (Step.del p _ (by constructor) Path.nil)
  rw [push_of_not_isId _ he]
  cases p with
  | nil => exact .refl
  | cons p e₀ =>
    simp only [pushNE]
    split_ifs with hs hc
    · have h1 : Step ((p.cons e₀).cons e) (p.cons (merge e₀ e hs)) := by
        cases e₀ <;> cases e <;>
          first
          | exact Step.compFwd p _ _ Path.nil
          | exact Step.compBwd p _ _ _ _ Path.nil
          | exact Bool.noConfusion hs
      exact rtg_cast_isId p hc (.single h1)
    · cases e₀ <;> cases e <;>
        first
        | exact .single (Step.compFwd p _ _ Path.nil)
        | exact .single (Step.compBwd p _ _ _ _ Path.nil)
        | exact Bool.noConfusion hs
    · exact .refl

/-- **Every word reduces to its normal form.** -/
theorem reflTransGen_norm {a b : VChain W q} (p : Path a b) :
    Relation.ReflTransGen Step p (norm p) := by
  induction p with
  | nil => exact .refl
  | cons p e ih => exact (reflTransGen_cons ih e).trans (reflTransGen_push _ e)

/-- A reduced word is its own normal form. -/
theorem norm_of_isReduced {a b : VChain W q} {p : Path a b} (hp : IsReduced p) : norm p = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    obtain ⟨hp', he, hl⟩ := (isReduced_cons_iff _ _).1 hp
    rw [norm_cons, ih hp', push_of_lastNotSame _ _ he hl]

lemma norm_norm {a b : VChain W q} (p : Path a b) : norm (norm p) = norm p :=
  norm_of_isReduced (norm_isReduced p)

/-! ### Concatenation -/

lemma reflTransGen_comp_right {a b c : VChain W q} {p p' : Path a b}
    (h : Relation.ReflTransGen Step p p') (r : Path b c) :
    Relation.ReflTransGen Step (p.comp r) (p'.comp r) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.concat_right r)

lemma reflTransGen_comp_left {a b c : VChain W q} {r r' : Path b c}
    (h : Relation.ReflTransGen Step r r') (l : Path a b) :
    Relation.ReflTransGen Step (l.comp r) (l.comp r') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.concat_left l)

/-- `R(R u v) = R(u v)`. -/
theorem norm_comp_norm_left {a b c : VChain W q} (p : Path a b) (r : Path b c) :
    norm ((norm p).comp r) = norm (p.comp r) :=
  (norm_eq_of_reflTransGen (reflTransGen_comp_right (reflTransGen_norm p) r)).symm

/-- `R(u R v) = R(u v)`. -/
theorem norm_comp_norm_right {a b c : VChain W q} (p : Path a b) (r : Path b c) :
    norm (p.comp (norm r)) = norm (p.comp r) :=
  (norm_eq_of_reflTransGen (reflTransGen_comp_left (reflTransGen_norm r) p)).symm

/-! ### Restriction -/

section Restriction

variable {p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk q)

omit [W.IsStableUnderComposition] in
lemma isId_restrict {x y : VChain W q} {e : Column x y} (h : IsId e) :
    IsId (e.restrict θ) := by
  cases h with
  | fwd => exact IsId.fwd _
  | bwd hF => exact IsId.bwd _ _

/-- Restriction maps a reduction step to a reduction step. -/
theorem step_restrict {a b : VChain W q} {p p'' : Path a b} (h : Step p p'') :
    Step ((restrictQ θ).mapPath p) ((restrictQ θ).mapPath p'') := by
  cases h with
  | compFwd l α α' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.compFwd _ _ _ _
  | compBwd l β hβ β' hβ' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.compBwd (x := (restrictQ θ).obj _) (y := (restrictQ θ).obj _)
      (z := (restrictQ θ).obj _) _ _ (fun _ => hβ _) _ (fun _ => hβ' _) _
  | del l e he r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.del _ _ (isId_restrict θ he) _

lemma reflTransGen_restrict {a b : VChain W q} {p p'' : Path a b}
    (h : Relation.ReflTransGen Step p p'') :
    Relation.ReflTransGen Step ((restrictQ θ).mapPath p) ((restrictQ θ).mapPath p'') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_restrict θ hs)

/-- **`R θ* R = R θ*`.** -/
theorem norm_restrict_norm {a b : VChain W q} (p : Path a b) :
    norm ((restrictQ θ).mapPath (norm p)) = norm ((restrictQ θ).mapPath p) :=
  (norm_eq_of_reflTransGen (reflTransGen_restrict θ (reflTransGen_norm p))).symm

end Restriction

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

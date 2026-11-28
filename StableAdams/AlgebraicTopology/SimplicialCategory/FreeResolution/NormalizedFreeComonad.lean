module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NormalizedFreeCategory
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The normalized free comonad: brackets, operators and markings

For the definitions of `DegreewiseHammockComparison.FreeCat`:

* `FMap_bracket`, `eps_bracket`, `delta_bracket`: `F H ⟨g⟩ = ⟨H g⟩`, `ε ⟨g⟩ = g` and
  `δ ⟨g⟩ = ⟨⟨g⟩⟩` for every arrow `g`, identities included;
* `dd`, `ss`: the operators `F^i ε F^{n-i}`, `F^i δ F^{n-i}` on `R_n C = F^{n+1} C`, by recursion
  on `i`;
* `FMap_mem`: `F G` sends `F W` into `F W'` when `G` sends `W` into `W'`;
* `mark`: the iterated markings `F^k W ⊆ F^k C`, multiplicative when `W` is
  (`mark_isMultiplicative`);
* `mark_succ_iff`, `allIn_cons_iff`: a word of `F^{n+1} C` is marked exactly when all of its
  letters are marked arrows of `F^n C`.
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- `F H ⟨g⟩ = ⟨H g⟩` for every arrow `g`. -/
lemma FMap_bracket (H : C ⥤ D) {x y : C} (g : x ⟶ y) :
    (FMap H).map (bracket g) = bracket (H.map g) := by
  by_cases h : IsIdArrow g
  · obtain hxy := h.eq; subst hxy
    rw [(isIdArrow_iff g).1 h, bracket_id, Functor.map_id, Functor.map_id, bracket_id]; rfl
  · rw [bracket_of_not g h]
    exact FMap_of H _

/-- `ε ⟨g⟩ = g`. -/
lemma eps_bracket {x y : C} (g : x ⟶ y) : (eps C).map (bracket g) = g := by
  by_cases h : IsIdArrow g
  · obtain hxy := h.eq; subst hxy
    rw [(isIdArrow_iff g).1 h, bracket_id, Functor.map_id]; rfl
  · rw [bracket_of_not g h]
    exact eps_of _

/-- `δ ⟨g⟩ = ⟨⟨g⟩⟩`. -/
lemma delta_bracket {x y : C} (g : x ⟶ y) : (delta C).map (bracket g) = bracket (bracket g) := by
  by_cases h : IsIdArrow g
  · obtain hxy := h.eq; subst hxy
    rw [(isIdArrow_iff g).1 h, bracket_id, Functor.map_id, bracket_id]; rfl
  · rw [bracket_of_not g h]
    exact delta_of _

local macro "strip" : tactic =>
  `(tactic| (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]))

/-! ### The face and degeneracy operators `F^i ε F^{n-i}`, `F^i δ F^{n-i}` -/

/-- The face `d_i = F^i ε F^{n-i} : R_n = F^{n+1} C ⟶ F^n C = R_{n-1}` (`R_{-1} = C`), by
recursion on `i` (junk for `i > n`). -/
noncomputable def dd : (n i : ℕ) → (X : Cat.{u, u}) → Fpow (n + 1) X ⟶ Fpow n X
  | n, 0, X => epsCat (Fpow n X)
  | 0, _ + 1, X => epsCat X
  | n + 1, i + 1, X => FCatMap (dd n i X)

/-- The degeneracy `s_i = F^i δ F^{n-i} : R_n ⟶ R_{n+1}` (junk for `i > n`). -/
noncomputable def ss : (n i : ℕ) → (X : Cat.{u, u}) → Fpow (n + 1) X ⟶ Fpow (n + 2) X
  | n, 0, X => deltaCat (Fpow n X)
  | 0, _ + 1, X => deltaCat X
  | n + 1, i + 1, X => FCatMap (ss n i X)

variable (X : Cat.{u, u})

@[simp] lemma dd_zero (n : ℕ) : dd n 0 X = epsCat (Fpow n X) := by cases n <;> rfl
@[simp] lemma dd_succ (n i : ℕ) : dd (n + 1) (i + 1) X = FCatMap (dd n i X) := rfl
@[simp] lemma ss_zero (n : ℕ) : ss n 0 X = deltaCat (Fpow n X) := by cases n <;> rfl
@[simp] lemma ss_succ (n i : ℕ) : ss (n + 1) (i + 1) X = FCatMap (ss n i X) := rfl

/-! ### Induced functors -/

variable {X} {Y Z : Cat.{u, u}}

lemma FpowMap_succ (k : ℕ) (G : X ⟶ Y) : FpowMap (k + 1) G = FCatMap (FpowMap k G) := rfl

/-! ### Marked subcategories and generators -/

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

lemma allIn_comp (W : MorphismProperty C) {x y z : NonId C} (p : Quiver.Path x y)
    (q : Quiver.Path y z) : AllIn W (p.comp q) ↔ AllIn W p ∧ AllIn W q := by
  induction q with
  | nil => simp [AllIn]
  | cons q a ih => simp only [Quiver.Path.comp_cons, AllIn, ih, and_assoc]

lemma allIn_bracket_of_isId (W : MorphismProperty C) {x y : C} (g : x ⟶ y) (h : IsIdArrow g) :
    AllIn W (bracket g) := by
  obtain hxy := h.eq; subst hxy
  rw [(isIdArrow_iff g).1 h, bracket_id]; trivial

lemma fProp_comp (W : MorphismProperty C) {x y z : F C} (p : x ⟶ y) (q : y ⟶ z) :
    FProp W (p ≫ q) ↔ FProp W p ∧ FProp W q :=
  allIn_comp W p q

lemma fProp_of (W : MorphismProperty C) {u v : NonId C} (a : u ⟶ v) :
    FProp W ((Paths.of (NonId C)).map a) ↔ W a.val :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

lemma fProp_bracket (W : MorphismProperty C) {x y : C} (g : x ⟶ y) (hg : W g) :
    FProp W (bracket g) := by
  by_cases h : IsIdArrow g
  · exact allIn_bracket_of_isId W g h
  · rw [bracket_of_not g h]; exact (fProp_of W _).2 hg

/-- **`F G` sends `F W` into `F W'`** when `G` sends `W` into `W'`. -/
theorem FMap_mem (G : C ⥤ D) (W : MorphismProperty C) (W' : MorphismProperty D)
    (hG : ∀ ⦃x y : C⦄ (f : x ⟶ y), W f → W' (G.map f)) :
    ∀ {x y : F C} (p : x ⟶ y), FProp W p → FProp W' ((FMap G).map p) := by
  refine Paths.induction (fun p => FProp W p → FProp W' ((FMap G).map p)) ?_ ?_
  · intro v _; rw [Functor.map_id]; trivial
  · intro u v w p q ih h
    rw [fProp_comp, fProp_of] at h
    rw [Functor.map_comp, FMap_of]
    exact (fProp_comp W' _ _).2 ⟨ih h.1, fProp_bracket W' _ (hG _ h.2)⟩

/-! ### The iterated markings -/

instance fProp_isMultiplicative (W : MorphismProperty C) :
    MorphismProperty.IsMultiplicative (FProp W) where
  id_mem _ := trivial
  comp_mem p q hp hq := (fProp_comp W p q).2 ⟨hp, hq⟩

/-- The marking `F^k W ⊆ F^k C`. -/
def mark {X : Cat.{u, u}} (W : MorphismProperty X) : (k : ℕ) → MorphismProperty (Fpow k X)
  | 0 => W
  | k + 1 => fun a b f => @FProp (Fpow k X) _ (mark W k) a b f

lemma mark_isMultiplicative {X : Cat.{u, u}} (W : MorphismProperty X)
    [MorphismProperty.IsMultiplicative W] :
    ∀ k, MorphismProperty.IsMultiplicative (mark W k)
  | 0 => ‹_›
  | k + 1 =>
    { id_mem := fun _ => trivial
      comp_mem := fun p q hp hq => (fProp_comp (C := Fpow k X) (mark W k) p q).2 ⟨hp, hq⟩ }

/-! ### The free-factor description -/

/-- A word of `R_n C` lies in `R_n W = F^{n+1} W` exactly when all of its letters are generators of
the first kind; the words of `R_n C` are the arbitrary words in both kinds of generators. -/
theorem mark_succ_iff {X : Cat.{u, u}} (W : MorphismProperty X) (n : ℕ)
    {a b : Fpow (n + 1) X} (f : a ⟶ b) :
    mark W (n + 1) f ↔ FProp (C := Fpow n X) (mark W n) f := Iff.rfl

theorem allIn_cons_iff {X : Cat.{u, u}} (W : MorphismProperty X) (n : ℕ)
    {x y z : NonId (Fpow n X)} (p : Quiver.Path x y) (a : y ⟶ z) :
    AllIn (mark W n) (p.cons a) ↔ AllIn (mark W n) p ∧ mark W n a.val := Iff.rfl

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat

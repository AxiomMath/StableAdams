module

public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The normalized free category and its resolution operators

Work in one universe `u` containing the objects, arrows and finite words of `C`
(`C : Type u`, `[Category.{u} C]`).

* `IsIdArrow f`: `f : x ⟶ y` is an identity in the total set of arrows, i.e.
  `⟨x, y, f⟩ = ⟨x, x, 1_x⟩` (the endpoint transport is part of the definition).
* `NonId C` (`U'C`): the objects of `C` and only its nonidentity arrows; `F C = Paths (U'C)`.
* `bracket f` (`⟨f⟩`): the singleton path of a nonidentity arrow, the empty path otherwise; a
  function on arrows with their endpoints, not a functor.
* `FMap G` (`F G`): `⟨a⟩ ↦ ⟨G a⟩` on generators, extended by the path lift (a nonidentity
  generator whose image is an identity is deleted).
* `eps C` (`ε_C : F C → C`): evaluation; `delta C` (`δ_C : F C → F² C`): `⟨a⟩ ↦ ⟨⟨a⟩⟩`.
* `FProp W`: for a wide subcategory `W ⊆ C`, the paths whose letters all lie in `W`, so that
  `F W ⊆ F C`.
* `R n C = F^{n+1} C`, with the degeneracy operators `s n i = F^i δ F^{n-i}` (`0 ≤ i ≤ n`) and
  the augmentation `aug n : R n C → C` evaluating all levels of brackets.

No comonad or simplicial identity is asserted here.
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat

variable {C : Type u} [Category.{u} C]

/-- `f` is an identity in the total set of arrows: `⟨x, y, f⟩ = ⟨x, x, 1_x⟩`. -/
def IsIdArrow {x y : C} (f : x ⟶ y) : Prop :=
  (⟨x, y, f⟩ : Σ a b : C, a ⟶ b) = ⟨x, x, 𝟙 x⟩

lemma IsIdArrow.eq {x y : C} {f : x ⟶ y} (h : IsIdArrow f) : x = y :=
  (congrArg (fun s : Σ a b : C, a ⟶ b => s.2.1) h).symm

lemma isIdArrow_id (x : C) : IsIdArrow (𝟙 x) := rfl

lemma isIdArrow_iff {x : C} (f : x ⟶ x) : IsIdArrow f ↔ f = 𝟙 x := by
  constructor
  · intro h
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨-, h3⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    exact eq_of_heq h3
  · rintro rfl
    rfl

variable (C) in
/-- `U'C`: the objects of `C` with only its nonidentity arrows. -/
def NonId : Type u := C

/-- A nonidentity arrow. -/
structure NonIdHom (x y : C) : Type u where
  /-- The arrow. -/
  val : x ⟶ y
  /-- It is not an identity. -/
  prop : ¬ IsIdArrow val

instance : Quiver.{u} (NonId C) where
  Hom x y := NonIdHom (C := C) x y

variable (C) in
/-- **The normalized free category** `F C = Paths (U'C)`. -/
abbrev F : Type u := Paths (NonId C)

/-- An object of `C`, as an object of `U'C`. -/
def nObj (x : C) : NonId C := x

/-- An object of `U'C`, as an object of `C`. -/
def unObj (x : NonId C) : C := x

/-- An object of `C`, as an object of `F C`. -/
def fObj (x : C) : F C := (Paths.of (NonId C)).obj (nObj x)

open Classical in
/-- `⟨f⟩`: the singleton path of a nonidentity arrow, the empty path of an identity. -/
noncomputable def bracket {x y : C} (f : x ⟶ y) : fObj x ⟶ fObj y :=
  if h : IsIdArrow f then eqToHom (by rw [h.eq]) else
    (Paths.of (NonId C)).map (X := nObj x) (Y := nObj y) ⟨f, h⟩

lemma bracket_of_not {x y : C} (f : x ⟶ y) (h : ¬ IsIdArrow f) :
    bracket f = (Paths.of (NonId C)).map (X := nObj x) (Y := nObj y) ⟨f, h⟩ := dite_eq_right h

lemma bracket_id (x : C) : bracket (𝟙 x) = 𝟙 (fObj x) :=
  dite_eq_left (isIdArrow_id x)

variable {D : Type u} [Category.{u} D]

/-- **`F G`**: `⟨a⟩ ↦ ⟨G a⟩` on generators, extended along paths. -/
noncomputable def FMap (G : C ⥤ D) : F C ⥤ F D :=
  Paths.lift
    { obj := fun x => fObj (G.obj (unObj x))
      map := fun {_ _} a => bracket (G.map a.val) }

lemma FMap_of (G : C ⥤ D) {x y : NonId C} (a : x ⟶ y) :
    (FMap G).map ((Paths.of (NonId C)).map a) = bracket (G.map a.val) :=
  Paths.lift_toPath _ _

/-- **`ε_C : F C → C`**, evaluation of paths. -/
noncomputable def eps (C : Type u) [Category.{u} C] : F C ⥤ C :=
  Paths.lift { obj := fun x => unObj x, map := fun {_ _} a => a.val }

lemma eps_of {x y : NonId C} (a : x ⟶ y) : (eps C).map ((Paths.of (NonId C)).map a) = a.val :=
  Paths.lift_toPath _ _

/-- **`δ_C : F C → F² C`**, `⟨a⟩ ↦ ⟨⟨a⟩⟩`. -/
noncomputable def delta (C : Type u) [Category.{u} C] : F C ⥤ F (F C) :=
  Paths.lift
    { obj := fun x => fObj ((Paths.of (NonId C)).obj x)
      map := fun {_ _} a => bracket ((Paths.of (NonId C)).map a) }

lemma delta_of {x y : NonId C} (a : x ⟶ y) :
    (delta C).map ((Paths.of (NonId C)).map a) = bracket ((Paths.of (NonId C)).map a) :=
  Paths.lift_toPath _ _

/-! ### Wide subcategories -/

/-- A path all of whose letters lie in `W`. -/
def AllIn (W : MorphismProperty C) {x : NonId C} : {y : NonId C} → Quiver.Path x y → Prop
  | _, .nil => True
  | _, .cons p a => AllIn W p ∧ W a.val

/-- `F W ⊆ F C` for a wide subcategory `W ⊆ C`: the paths in the nonidentity arrows of `W`. -/
def FProp (W : MorphismProperty C) : MorphismProperty (F C) := fun _ _ p => AllIn W p

/-! ### The iterates `F^k` and the operators -/

/-- `F` on bundled categories. -/
noncomputable def FCat (X : Cat.{u, u}) : Cat.{u, u} := Cat.of (F X)

/-- `F` on functors. -/
noncomputable def FCatMap {X Y : Cat.{u, u}} (G : X ⟶ Y) : FCat X ⟶ FCat Y :=
  (FMap G.toFunctor).toCatHom

/-- `F^k X`. -/
noncomputable def Fpow : ℕ → Cat.{u, u} → Cat.{u, u}
  | 0, X => X
  | k + 1, X => FCat (Fpow k X)

/-- `F^k` on functors. -/
noncomputable def FpowMap : (k : ℕ) → {X Y : Cat.{u, u}} → (X ⟶ Y) → (Fpow k X ⟶ Fpow k Y)
  | 0, _, _, G => G
  | k + 1, _, _, G => FCatMap (FpowMap k G)

lemma Fpow_add (i j : ℕ) (X : Cat.{u, u}) : Fpow i (Fpow j X) = Fpow (j + i) X := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change FCat (Fpow i (Fpow j X)) = FCat (Fpow (j + i) X)
    rw [ih]

/-- `ε` on bundled categories. -/
noncomputable def epsCat (X : Cat.{u, u}) : FCat X ⟶ X := (eps X).toCatHom

/-- `δ` on bundled categories. -/
noncomputable def deltaCat (X : Cat.{u, u}) : FCat X ⟶ FCat (FCat X) := (delta X).toCatHom

/-- `R_n C = F^{n+1} C`. -/
noncomputable def R (n : ℕ) (X : Cat.{u, u}) : Cat.{u, u} := Fpow (n + 1) X

/-- **The proposed degeneracy operator** `s_i = F^i δ F^{n-i} : R_n → R_{n+1}`,
`0 ≤ i ≤ n`. -/
noncomputable def s (n i : ℕ) (hi : i ≤ n) (X : Cat.{u, u}) : Fpow (n + 1) X ⟶ Fpow (n + 2) X :=
  eqToHom ((Fpow_add i (n - i + 1) X).trans (congrArg (Fpow · X) (by omega))).symm ≫
    FpowMap i (deltaCat (Fpow (n - i) X)) ≫
    eqToHom ((Fpow_add i (n - i + 2) X).trans (congrArg (Fpow · X) (by omega)))

/-- **The augmentation** `R_n C → C`, evaluating all levels of brackets. -/
noncomputable def aug : (n : ℕ) → (X : Cat.{u, u}) → R n X ⟶ X
  | 0, X => epsCat X
  | n + 1, X => epsCat (Fpow (n + 1) X) ≫ aug n X

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat

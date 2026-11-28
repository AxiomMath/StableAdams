module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.EndpointAction
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.SplitCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Signs of concatenations and vertical families through an insertion

Tools for the identity-column insertions `insF I`:

* `cat_s_lt`, `cat_s_ge`: the sign of a concatenation `cat a b` at a position in the first or in
  the second factor;
* `insF_nb`: a vertical family commuting with the columns of a hammock still does so after an
  identity column is inserted;
* `shom_hext`: arrows of split categories agree heterogeneously when their components do;
* `prod_comp_prod`: composition of product functors.
-/

open CategoryTheory Opposite MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
 StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

/-! ### Generic tools -/

section Gen

variable {C : Type*} [Category C] {W : MorphismProperty C} [W.IsMultiplicative]

lemma v_heq {w : SWord} {x y : C} {A B : Ham W w x y} (f : HamHom A B) {i i' : Vtx w}
    (h : i = i') : HEq (f.v i) (f.v i') := by subst h; rfl

/-- Arrows of split categories agree heterogeneously when their components do. -/
lemma shom_hext {s t : SWord} {x y : C} {X Y X' Y' : SObj W s t x y} (hX : X = X') (hY : Y = Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (hu : HEq (f : SHom X Y).u (g : SHom X' Y').u)
    (hb : ∀ a, HEq ((f : SHom X Y).vb a) ((g : SHom X' Y').vb a))
    (ha : ∀ b, HEq ((f : SHom X Y).va b) ((g : SHom X' Y').va b)) : HEq f g := by
  subst hX hY
  exact heq_of_eq (SHom.ext' (eq_of_heq hu) (fun a => eq_of_heq (hb a)) (fun b => eq_of_heq (ha b)))

end Gen

/-! ### Signs of a concatenation -/

section Cat

variable {s' s : SWord} (I : Ins s' s) (t : SWord)

lemma cat_s_lt {a b : SWord} (j : Fin (cat a b).n) (h : j.val < a.n) :
    (cat a b).s j = a.s ⟨j.val, h⟩ := by
  conv_lhs => rw [show j = pl a b ⟨j.val, h⟩ from Fin.ext rfl]
  exact sign_pl _ _ _

lemma cat_s_ge {a b : SWord} (j : Fin (cat a b).n) (h : a.n ≤ j.val) :
    (cat a b).s j = b.s ⟨j.val - a.n, by have := j.isLt; change j.val < a.n + b.n at this; omega⟩ := by
  conv_lhs => rw [show j = pr a b ⟨j.val - a.n, by have := j.isLt; change j.val < a.n + b.n at this; omega⟩
    from Fin.ext (by simp; omega)]
  exact sign_pr _ _ _

end Cat

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
 StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

/-! ### Vertical families through an insertion -/

section VB

variable {C : Type*} [Category C] {W : MorphismProperty C} [W.IsMultiplicative]

omit [W.IsMultiplicative] in
lemma conj_nb {w : SWord} {G G' : Vtx w ⥤q C} (vb : ∀ a, G.obj a ⟶ G'.obj a) {i j k l : Vtx w}
    (e : k ⟶ l) (hn : G.map e ≫ vb l = vb k ≫ G'.map e) (h1 : i = k) (h2 : j = l) :
    (eqToHom (congrArg G.obj h1) ≫ G.map e ≫ eqToHom (congrArg G.obj h2).symm) ≫ vb j =
      vb i ≫ eqToHom (congrArg G'.obj h1) ≫ G'.map e ≫ eqToHom (congrArg G'.obj h2).symm := by
  subst h1 h2; simpa using hn

omit [W.IsMultiplicative] in
lemma eq_nb {w : SWord} {G G' : Vtx w ⥤q C} (vb : ∀ a, G.obj a ⟶ G'.obj a) {k l : Vtx w}
    (h : k = l) : eqToHom (congrArg G.obj h) ≫ vb l = vb k ≫ eqToHom (congrArg G'.obj h) := by
  subst h; simp

omit [W.IsMultiplicative] in
lemma vb_congr {w : SWord} {G G' : Vtx w ⥤q C} (vb : ∀ a, G.obj a ⟶ G'.obj a) {k l : Vtx w}
    (h : k = l) : vb k = eqToHom (congrArg G.obj h) ≫ vb l ≫ eqToHom (congrArg G'.obj h).symm := by
  subst h; simp

variable {s' s : SWord} (I : Ins s' s)

/-- A vertical family commuting with the columns still does so after inserting an identity
column. -/
lemma insF_nb {x x' z z' : C} {B : Ham W s' x z} {B' : Ham W s' x' z'}
    (vb : ∀ a, B.G.obj a ⟶ B'.G.obj a)
    (nb : ∀ {i j : Vtx s'} (e : i ⟶ j), B.G.map e ≫ vb j = vb i ≫ B'.G.map e)
    {i j : Vtx s} (e : i ⟶ j) :
    ((insF I x z).obj B).G.map e ≫ vb (toV (I.d j)) =
      vb (toV (I.d i)) ≫ ((insF I x' z').obj B').G.map e := by
  refine gen_cases (P := fun {i j} (e : i ⟶ j) =>
    ((insF I x z).obj B).G.map e ≫ vb (toV (I.d j)) =
      vb (toV (I.d i)) ≫ ((insF I x' z').obj B').G.map e) (fun p h => ?_) (fun p h => ?_) e
  · change (mkH (insDat I (dataOf (𝟭 _))) B).G.map _ ≫ _ =
      _ ≫ (mkH (insDat I (dataOf (𝟭 _))) B').G.map _
    rw [mkH_map_fwd, mkH_map_fwd]
    by_cases hp : p.val = I.m
    · rw [insDat_cf_eq _ _ _ _ _ hp, insDat_cf_eq _ _ _ _ _ hp]
      exact eq_nb (G := B.G) (G' := B'.G) vb (I.d_eq p hp)
    · rw [insDat_cf_ne _ _ _ _ _ hp, insDat_cf_ne _ _ _ _ _ hp]
      exact conj_nb (G := B.G) (G' := B'.G) vb _ (nb _) (I.d_castSucc p hp) (I.d_succ p hp)
  · change (mkH (insDat I (dataOf (𝟭 _))) B).G.map _ ≫ _ =
      _ ≫ (mkH (insDat I (dataOf (𝟭 _))) B').G.map _
    rw [mkH_map_bwd, mkH_map_bwd]
    by_cases hp : p.val = I.m
    · rw [insDat_cb_eq _ _ _ _ _ hp, insDat_cb_eq _ _ _ _ _ hp]
      exact eq_nb (G := B.G) (G' := B'.G) vb (I.d_eq p hp).symm
    · rw [insDat_cb_ne _ _ _ _ _ hp, insDat_cb_ne _ _ _ _ _ hp]
      exact conj_nb (G := B.G) (G' := B'.G) vb _ (nb _) (I.d_succ p hp) (I.d_castSucc p hp)

end VB

/-! ### Identities along equalities -/

section SIns

variable {C : Type*} [Category C] {W : MorphismProperty C} [W.IsMultiplicative]
  {s' s : SWord} (I : Ins s' s) (t : SWord) (x y : C)

lemma hid' {A A' : C} (h : A = A') : HEq (𝟙 A) (𝟙 A') := by subst h; rfl

end SIns

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
 StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD

/-! ### Products of functors -/

section Gr

variable {C : Type u} [Category.{u} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {s' s : SWord} (I : Ins s' s) (hm : I.m < s'.n) (hs' : 0 < s'.n) (hs : 0 < s.n)
  (hl' : s'.s (lp hs') = false) (hl : s.s (lp hs) = false) (x : C)

variable {I hm hs' hs hl' hl x}

variable (I hm hs' hs hl' hl x)

omit [W.IsMultiplicative] in
lemma prod_comp_prod {A B A' B' A'' B'' : Type*} [Category A] [Category B] [Category A']
    [Category B'] [Category A''] [Category B''] (F : A ⥤ A') (G : B ⥤ B') (H : A' ⥤ A'')
    (K : B' ⥤ B'') : F.prod G ⋙ H.prod K = (F ⋙ H).prod (G ⋙ K) := rfl

end Gr

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

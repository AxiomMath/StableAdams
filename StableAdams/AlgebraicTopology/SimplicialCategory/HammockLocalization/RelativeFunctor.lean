module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SimplicialCategory
public import Mathlib.Order.BourbakiWitt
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
# Relative functors act on `H(C, W)`

A relative functor
`F : (C, W) → (D, W')` (a functor with `W ⊆ F⁻¹ W'`) acts on every object and arrow of a word
(`wordMap`) and then normalizes (`RWord.map`). The normalized action

* commutes with normalized row restriction (`RWord.map_restrict`), so (for `C`, `D` in the same
  universes) it is a map of simplicial sets `homMap F hF X Y : H(C,W)(X,Y) ⟶ H(D,W')(FX,FY)`;
* preserves normalized concatenation and the empty word (`RWord.map_comp`, `RWord.map_nil`),
  giving an enriched functor `enrichedMap F hF : H(C,W) ⥤ H(D,W')` when the universes agree;
* respects identities and composites of relative functors (`RWord.map_id`, `RWord.map_map`).
-/

open CategoryTheory Quiver MonoidalCategory Simplicial

universe v u v' u' v'' u''

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column

/-! ### Generic cast lemmas for paths -/

lemma path_cast_comp {V : Type*} [Quiver V] {a b c a' b' c' : V} (ha : a = a') (hb : b = b')
    (hc : c = c') (p : Path a b) (r : Path b c) :
    (p.comp r).cast ha hc = (p.cast ha hb).comp (r.cast hb hc) := by
  subst ha hb hc; rfl

lemma prefunctor_mapPath_cast {V V' : Type*} [Quiver V] [Quiver V'] (G : V ⥤q V')
    {a b a' b' : V} (ha : a = a') (hb : b = b') (p : Path a b) :
    G.mapPath (p.cast ha hb) = (G.mapPath p).cast (congrArg G.obj ha) (congrArg G.obj hb) := by
  subst ha hb; rfl

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
  {D : Type u'} [Category.{v'} D] {W' : MorphismProperty D}
  {q : ℕ}

lemma reflTransGen_cast [W.IsStableUnderComposition] {a b a' b' : VChain W q} (ha : a = a')
    (hb : b = b') {p p' : Path a b} (h : Relation.ReflTransGen Step p p') :
    Relation.ReflTransGen Step (p.cast ha hb) (p'.cast ha hb) := by
  subst ha hb; simpa using h

lemma norm_cast [W.IsStableUnderComposition] {a b a' b' : VChain W q} (ha : a = a') (hb : b = b')
    (p : Path a b) : norm (p.cast ha hb) = (norm p).cast ha hb := by
  subst ha hb; simp

/-! ### The action on chains, columns and words -/

variable (F : C ⥤ D) (hF : W ≤ W'.inverseImage F)

/-- The image of a vertical chain. -/
def chainMap (c : VChain W q) : VChain W' q where
  F := c.F ⋙ F
  mem h := hF _ (c.mem h)

/-- The image of a column. -/
def colMap {c d : VChain W q} : Column c d → Column (chainMap F hF c) (chainMap F hF d)
  | fwd α => fwd (Functor.whiskerRight α F)
  | bwd β hβ => bwd (Functor.whiskerRight β F) (fun i => hF _ (hβ i))

/-- The action on the column quiver. -/
def mapQ : VChain W q ⥤q VChain W' q where
  obj c := chainMap F hF c
  map e := colMap F hF e

lemma chainMap_const [W.ContainsIdentities] [W'.ContainsIdentities] (X : C) :
    chainMap F hF (VChain.const (W := W) q X) = VChain.const q (F.obj X) :=
  VChain.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp [chainMap, VChain.const]; rfl))

/-- **A relative functor acts on every object and arrow of a word.** -/
def wordMap [W.ContainsIdentities] [W'.ContainsIdentities] {X Y : C}
    (w : HammockWord (W := W) q X Y) : HammockWord (W := W') q (F.obj X) (F.obj Y) :=
  ((mapQ F hF).mapPath w).cast (chainMap_const F hF X) (chainMap_const F hF Y)

lemma isId_map {c d : VChain W q} {e : Column c d} (h : IsId e) : IsId (colMap F hF e) := by
  cases h with
  | fwd =>
    have key : ∀ α : (chainMap F hF c).F ⟶ (chainMap F hF c).F, α = 𝟙 _ →
        IsId (Column.fwd α : Column (chainMap F hF c) (chainMap F hF c)) := by
      rintro α rfl; exact IsId.fwd _
    exact key _ (Functor.whiskerRight_id' _)
  | bwd hc =>
    have key : ∀ (β : (chainMap F hF c).F ⟶ (chainMap F hF c).F) (hβ : ∀ i, W' (β.app i)),
        β = 𝟙 _ → IsId (Column.bwd β hβ : Column (chainMap F hF c) (chainMap F hF c)) := by
      rintro β hβ rfl; exact IsId.bwd _ _
    exact key _ _ (Functor.whiskerRight_id' _)

lemma colMap_compFwd [W.IsStableUnderComposition] [W'.IsStableUnderComposition]
    {x y z : VChain W q} (α : x.F ⟶ y.F) (α' : y.F ⟶ z.F) :
    (mapQ F hF).map (Column.compFwd α α' : x ⟶ z) =
      Column.compFwd (F := chainMap F hF x) (G := chainMap F hF y) (H := chainMap F hF z)
        (Functor.whiskerRight α F) (Functor.whiskerRight α' F) := by
  simp only [mapQ, colMap, Column.compFwd, Functor.whiskerRight_comp]; rfl

lemma colMap_compBwd [W.IsStableUnderComposition] [W'.IsStableUnderComposition]
    {x y z : VChain W q} (β : y.F ⟶ x.F) (hβ : ∀ i, W (β.app i)) (β' : z.F ⟶ y.F)
    (hβ' : ∀ i, W (β'.app i)) :
    (mapQ F hF).map (Column.compBwd β hβ β' hβ' : x ⟶ z) =
      Column.compBwd (F := chainMap F hF x) (G := chainMap F hF y) (H := chainMap F hF z)
        (Functor.whiskerRight β F) (fun i => hF _ (hβ i)) (Functor.whiskerRight β' F)
        (fun i => hF _ (hβ' i)) := by
  simp only [mapQ, colMap, Column.compBwd, Functor.whiskerRight_comp]; rfl

/-- A relative functor preserves each reduction. -/
theorem step_map [W.IsStableUnderComposition] [W'.IsStableUnderComposition]
    {a b : VChain W q} {p p' : Path a b} (h : Step p p') :
    Step ((mapQ F hF).mapPath p) ((mapQ F hF).mapPath p') := by
  cases h with
  | compFwd l α α' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    rw [colMap_compFwd]
    exact Step.compFwd (x := (mapQ F hF).obj _) (y := (mapQ F hF).obj _)
      (z := (mapQ F hF).obj _) _ _ _ _
  | compBwd l β hβ β' hβ' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    rw [colMap_compBwd]
    exact Step.compBwd (x := (mapQ F hF).obj _) (y := (mapQ F hF).obj _)
      (z := (mapQ F hF).obj _) _ (Functor.whiskerRight β F) (fun i => hF _ (hβ i))
      (Functor.whiskerRight β' F) (fun i => hF _ (hβ' i)) _
  | del l e he r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.del _ _ (isId_map F hF he) _

lemma reflTransGen_map [W.IsStableUnderComposition] [W'.IsStableUnderComposition]
    {a b : VChain W q} {p p' : Path a b} (h : Relation.ReflTransGen Step p p') :
    Relation.ReflTransGen Step ((mapQ F hF).mapPath p) ((mapQ F hF).mapPath p') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_map F hF hs)

variable [W.IsMultiplicative] [W'.IsMultiplicative]

lemma wordMap_reflTransGen {X Y : C} {w w' : HammockWord (W := W) q X Y}
    (h : Relation.ReflTransGen Step w w') :
    Relation.ReflTransGen Step (wordMap F hF w) (wordMap F hF w') :=
  reflTransGen_cast _ _ (reflTransGen_map F hF h)

lemma norm_map_norm {X Y : C} (w : HammockWord (W := W) q X Y) :
    norm (wordMap F hF (norm w)) = norm (wordMap F hF w) :=
  (norm_eq_of_reflTransGen (wordMap_reflTransGen F hF (reflTransGen_norm w))).symm

lemma wordMap_concat {X Y Z : C} (w : HammockWord (W := W) q X Y)
    (w' : HammockWord (W := W) q Y Z) :
    wordMap F hF (w.concat w') = (wordMap F hF w).concat (wordMap F hF w') := by
  unfold wordMap HammockWord.concat
  rw [Prefunctor.mapPath_comp]
  exact path_cast_comp _ _ _ _ _

omit [W.IsMultiplicative] [W'.IsMultiplicative] in
lemma restrictQ_mapPath_mapQ {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {a b : VChain W q} : ∀ (w : Path a b),
    (restrictQ θ).mapPath ((mapQ F hF).mapPath w) = (mapQ F hF).mapPath ((restrictQ θ).mapPath w)
  | Path.nil => rfl
  | Path.cons w e => by
    simp only [Prefunctor.mapPath_cons]
    rw [restrictQ_mapPath_mapQ θ w]
    cases e <;> rfl

lemma wordMap_restrict {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y : C} (w : HammockWord (W := W) q X Y) :
    HammockWord.restrict θ (wordMap F hF w) = wordMap F hF (HammockWord.restrict θ w) := by
  unfold wordMap HammockWord.restrict
  refine (prefunctor_mapPath_cast (restrictQ θ) _ _ _).trans ?_
  apply eq_of_heq
  refine (Quiver.Path.cast_heq _ _ _).trans ?_
  refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
  exact heq_of_eq (restrictQ_mapPath_mapQ F hF θ w)

/-- **The normalized action** of a relative functor on reduced words. -/
noncomputable def RWord.map {X Y : C} (w : RWord W q X Y) : RWord W' q (F.obj X) (F.obj Y) :=
  ⟨norm (wordMap F hF w.1), norm_isReduced _⟩

/-- The normalized action commutes with normalized row restriction. -/
theorem RWord.map_restrict {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord W q X Y) : (w.map F hF).restrict θ = (w.restrict θ).map F hF := by
  apply Subtype.ext
  change norm (HammockWord.restrict θ (norm (wordMap F hF w.1))) =
    norm (wordMap F hF (norm (w.1.restrict θ)))
  refine (norm_restrict_norm θ _).trans ?_
  rw [norm_map_norm]
  exact congrArg norm (wordMap_restrict F hF θ w.1)

/-- The normalized action preserves normalized concatenation. -/
theorem RWord.map_comp {X Y Z : C} (w : RWord W q X Y) (w' : RWord W q Y Z) :
    (w.comp w').map F hF = (w.map F hF).comp (w'.map F hF) := by
  apply Subtype.ext
  change norm (wordMap F hF (norm (w.1.concat w'.1))) =
    norm (HammockWord.concat (norm (wordMap F hF w.1)) (norm (wordMap F hF w'.1)))
  rw [norm_map_norm]
  refine Eq.trans ?_ (norm_comp_norm_left _ _).symm
  refine Eq.trans ?_ (norm_comp_norm_right _ _).symm
  exact congrArg norm (wordMap_concat F hF w.1 w'.1)

/-- The normalized action preserves the empty word. -/
theorem RWord.map_nil (X : C) : (RWord.nil (W := W) q X).map F hF = RWord.nil q (F.obj X) := by
  apply Subtype.ext
  change norm (Path.nil.cast _ _) = Path.nil
  rw [Quiver.Path.cast_nil, norm_nil]

/-- The identity relative functor acts as the identity. -/
theorem RWord.map_id {X Y : C} (w : RWord W q X Y) :
    w.map (𝟭 C) (fun _ _ _ h => h) = w := by
  apply Subtype.ext
  change norm (wordMap (𝟭 C) _ w.1) = w.1
  have : wordMap (𝟭 C) (fun _ _ _ h => h) w.1 = w.1 := by
    unfold wordMap
    have h : ∀ {a b : VChain W q} (p : Path a b),
        (mapQ (𝟭 C) (W' := W) (fun _ _ _ h => h)).mapPath p = p := by
      intro a b p
      induction p with
      | nil => rfl
      | cons p e ih =>
        change Path.cons ((mapQ (𝟭 C) (W' := W) (fun _ _ _ h => h)).mapPath p) _ = _
        rw [ih]
        cases e <;> rfl
    apply eq_of_heq
    exact (Quiver.Path.cast_heq _ _ _).trans (heq_of_eq (h w.1))
  exact (congrArg norm this).trans (norm_of_isReduced w.2)

variable {E : Type u''} [Category.{v''} E] {W'' : MorphismProperty E} [W''.IsMultiplicative]
  (G : D ⥤ E) (hG : W' ≤ W''.inverseImage G)

omit [W.IsMultiplicative] [W'.IsMultiplicative] [W''.IsMultiplicative] in
lemma mapQ_comp_mapPath {a b : VChain W q} : ∀ (p : Path a b),
    (mapQ (F ⋙ G) (W' := W'') (fun _ _ _ h => hG _ (hF _ h))).mapPath p =
      (mapQ G hG).mapPath ((mapQ F hF).mapPath p)
  | Path.nil => rfl
  | Path.cons p e => by
    simp only [Prefunctor.mapPath_cons]
    rw [mapQ_comp_mapPath p]
    cases e <;> rfl

/-- **Composites of relative functors act as composites.** -/
theorem RWord.map_map {X Y : C} (w : RWord W q X Y) :
    w.map (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) = (w.map F hF).map G hG := by
  apply Subtype.ext
  change norm (wordMap (F ⋙ G) _ w.1) =
    norm (wordMap G hG (norm (wordMap F hF w.1)))
  rw [norm_map_norm]
  congr 1
  unfold wordMap
  apply eq_of_heq
  refine (Quiver.Path.cast_heq _ _ _).trans ?_
  refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
  refine HEq.trans ?_ (heq_of_eq (prefunctor_mapPath_cast (mapQ G hG) _ _ _)).symm
  refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
  exact heq_of_eq (mapQ_comp_mapPath F hF G hG w.1)

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type u} [Category.{v} D] {W' : MorphismProperty D} [W'.IsMultiplicative]

/-! ### The simplicial maps and the enriched functor -/

/-- The action as a map of simplicial sets `H(C,W)(X,Y) ⟶ H(D,W')(FX,FY)`. -/
noncomputable def homMap (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (X Y : C) : hom W X Y ⟶ hom W' (F.obj X) (F.obj Y) where
  app n := TypeCat.ofHom fun w => RWord.map F hF w
  naturality n m f := by
    ext w
    exact (RWord.map_restrict F hF f.unop w).symm

/-- **The simplicial functor `H(C,W) ⥤ H(D,W')`** induced by a relative functor. -/
noncomputable def enrichedMap (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) :
    EnrichedFunctor SSet.{max u v} (HCat W) (HCat W') where
  obj X := F.obj X
  map X Y := homMap F hF X Y
  map_id X := by
    ext n w
    exact RWord.map_nil F hF (q := n.unop.len) X
  map_comp X Y Z := by
    ext n w
    exact RWord.map_comp F hF w.1 w.2

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

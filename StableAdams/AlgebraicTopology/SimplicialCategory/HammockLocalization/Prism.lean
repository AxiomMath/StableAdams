module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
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
# Prisms of chains of relative natural transformations on hammocks

Let `(C, W)`, `(D, V)` be relative categories
(`W`, `V` wide multiplicative) and let `T : TChain W V r` be a chain
`F₀ ⇒ F₁ ⇒ ⋯ ⇒ F_r : C ⥤ D` of relative functors and natural transformations, given as a
functor `T.Φ : [r] ⥤ (C ⥤ D)` (so the composites `F_i ⇒ F_j` are `T.Φ.map (i ≤ j)`), all of whose
components lie in `V`.

For a width-`q` word `u` from `X` to `Y` and `λ : [q] → [r]` (a `q`-simplex of `Δ[r]`),
`prismWord T λ u` is the width-`q` word whose row `j` applies `F_{λ j}` to every object and arrow
of `u`, with one forward prefix column at `X` (the composite `F₀ X → F_{λ j} X`) and one forward
suffix column at `Y` (the composite `F_{λ j} Y → F_r Y`); the vertical arrow between rows `j ≤ k`
at an object column `A` is `F_{λ j}(A_j → A_k)` followed by the transformation composite
`F_{λ j} A_k → F_{λ k} A_k` (`chainΛ`, via `Functor.uncurry`).  `prism T w λ` is its normal
form.

* `prism_restrict`: the construction commutes with all row operators, so it is a simplicial map
  `prismMap T X Y : H(C,W)(X,Y) ⊗ Δ[r] ⟶ H(D,V)(F₀X, F_rY)` (when the universes agree; the
  componentwise statement holds in arbitrary universes);
* `prism_cst`: at a vertex `i` it is the map obtained by prefixing the composite `F₀X → F_iX`,
  applying `F_i` to the word (`HammockColumnNormalization.Hammock.RWord.map`) and suffixing `F_iY → F_rY`;
  at the vertices `0` and `r` the identity column is deleted (`prism_cst_zero`, `prism_cst_last`,
  and `prism_one` for `r = 1`).

This is a statement about concrete prism identities, not a universal property of a localization.
-/

open CategoryTheory Opposite Simplicial Quiver

universe v u v' u' v'' u''

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Prism

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]
  {D : Type u'} [Category.{v'} D] (V : MorphismProperty D) [V.IsMultiplicative]

/-- **A chain `F₀ ⇒ ⋯ ⇒ F_r` of relative functors and transformations with components in `V`.** -/
structure TChain (r : ℕ) where
  /-- The chain, as a functor from the ordinal `[r]`. -/
  Φ : Fin (r + 1) ⥤ (C ⥤ D)
  /-- Every `F_i` is a relative functor. -/
  rel : ∀ i, W ≤ V.inverseImage (Φ.obj i)
  /-- Every transformation component lies in `V`. -/
  mem : ∀ {i j : Fin (r + 1)} (h : i ⟶ j) (X : C), V ((Φ.map h).app X)

variable {W V} {r : ℕ} (T : TChain W V r)

/-- A chain of `r` successive transformations `α_i : F_{i-1} ⇒ F_i` with components in `V` has all
its composites in `V`. -/
theorem mem_of_succ (Φ : Fin (r + 1) ⥤ (C ⥤ D))
    (h : ∀ (i : Fin r) (X : C), V ((Φ.map (homOfLE i.castSucc_le_succ)).app X)) :
    ∀ {a b : Fin (r + 1)} (f : a ⟶ b) (X : C), V ((Φ.map f).app X) := by
  intro a b f X
  have key : ∀ k : ℕ, ∀ (b : Fin (r + 1)) (f : a ⟶ b), b.val = a.val + k →
      V ((Φ.map f).app X) := by
    intro k
    induction k with
    | zero =>
      intro b f hb
      obtain rfl : b = a := Fin.ext (by omega)
      rw [Subsingleton.elim f (𝟙 _), Φ.map_id]
      exact V.id_mem _
    | succ k ih =>
      intro b f hb
      obtain ⟨i, rfl⟩ : ∃ i : Fin r, i.succ = b :=
        ⟨⟨b.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have g : a ⟶ i.castSucc := homOfLE (by rw [Fin.le_iff_val_le_val]; simp at hb ⊢; omega)
      rw [show f = g ≫ homOfLE i.castSucc_le_succ from Subsingleton.elim _ _, Φ.map_comp,
        NatTrans.comp_app]
      exact V.comp_mem _ _ (ih _ g (by simp at hb ⊢; omega)) (h i X)
  exact key (b.val - a.val) b f (by have := leOfHom f; rw [Fin.le_iff_val_le_val] at this; omega)

/-- A chain from its `r` successive transformations. -/
def TChain.ofSucc (Φ : Fin (r + 1) ⥤ (C ⥤ D)) (rel : ∀ i, W ≤ V.inverseImage (Φ.obj i))
    (h : ∀ (i : Fin r) (X : C), V ((Φ.map (homOfLE i.castSucc_le_succ)).app X)) : TChain W V r :=
  ⟨Φ, rel, mem_of_succ Φ h⟩

namespace TChain

/-- The uncurried chain `[r] × C ⥤ D`. -/
abbrev U : Fin (r + 1) × C ⥤ D := Functor.uncurry.obj T.Φ

/-- A morphism of `[r] × C`. -/
abbrev pm {a a' : Fin (r + 1)} {x x' : C} (f : a ⟶ a') (g : x ⟶ x') :
    ((a, x) : Fin (r + 1) × C) ⟶ (a', x') := (f, g)

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma U_map_pm {a a' : Fin (r + 1)} {x x' : C} (f : a ⟶ a') (g : x ⟶ x') :
    T.U.map (pm f g) = (T.Φ.map f).app x ≫ (T.Φ.obj a').map g := rfl

omit [W.IsMultiplicative] [V.IsMultiplicative] in
lemma U_map_pm_comp {a a' a'' : Fin (r + 1)} {x x' x'' : C} (f : a ⟶ a') (g : x ⟶ x')
    (f' : a' ⟶ a'') (g' : x' ⟶ x'') :
    T.U.map (pm f g) ≫ T.U.map (pm f' g') = T.U.map (pm (f ≫ f') (g ≫ g')) :=
  (T.U.map_comp (pm f g) (pm f' g')).symm

omit [W.IsMultiplicative] in
lemma U_mem {a b : Fin (r + 1) × C} (f : a ⟶ b) (hf : W f.2) : V (T.U.map f) :=
  V.comp_mem _ _ (T.mem _ _) (T.rel _ _ hf)

end TChain

/-- The ordinal map `λ` as a functor. -/
abbrev lamF {q : ℕ} (lam : SimplexCategory.mk q ⟶ SimplexCategory.mk r) : Fin (q + 1) ⥤ Fin (r + 1) :=
  lam.toOrderHom.monotone.functor

variable {q : ℕ} (lam : SimplexCategory.mk q ⟶ SimplexCategory.mk r)

/-- **The rows of a chain**: row `j` is `F_{λ j}(A_j)`. -/
def chainΛ (c : VChain W q) : VChain V q where
  F := (lamF lam).prod' c.F ⋙ T.U
  mem h := T.U_mem _ (c.mem h)

/-- The image of a column: `F_{λ j}` applied in row `j`. -/
def colΛ {c d : VChain W q} : Column c d → Column (chainΛ T lam c) (chainΛ T lam d)
  | .fwd α => .fwd (Functor.whiskerRight (NatTrans.prod' (𝟙 (lamF lam)) α) T.U)
  | .bwd β hβ => .bwd (Functor.whiskerRight (NatTrans.prod' (𝟙 (lamF lam)) β) T.U)
      (fun j => T.U_mem _ (hβ j))

/-- The action on the column quiver. -/
def ΛQ : VChain W q ⥤q VChain V q where
  obj c := chainΛ T lam c
  map e := colΛ T lam e

/-- The prefix column `F₀ X → F_{λ j} X`. -/
def prefixNT (X : C) :
    (VChain.const (W := V) q ((T.Φ.obj 0).obj X)).F ⟶ (chainΛ T lam (VChain.const q X)).F :=
    { app := fun j => T.U.map (TChain.pm (homOfLE (Fin.zero_le ((lamF lam).obj j))) (𝟙 X))
      naturality := fun j k h => by
        change 𝟙 _ ≫ T.U.map (TChain.pm (homOfLE (Fin.zero_le _)) (𝟙 X)) =
          T.U.map (TChain.pm (homOfLE (Fin.zero_le _)) (𝟙 X)) ≫
            T.U.map (TChain.pm ((lamF lam).map h) (𝟙 X))
        rw [Category.id_comp, T.U_map_pm_comp, Category.comp_id]; rfl }

/-- The prefix column. -/
def prefixCol (X : C) :
    Column (VChain.const (W := V) q ((T.Φ.obj 0).obj X)) (chainΛ T lam (VChain.const q X)) :=
  .fwd (prefixNT T lam X)

/-- The suffix transformation `F_{λ j} Y → F_r Y`. -/
def suffixNT (Y : C) :
    (chainΛ T lam (VChain.const q Y)).F ⟶ (VChain.const (W := V) q ((T.Φ.obj (Fin.last r)).obj Y)).F :=
    { app := fun j => T.U.map (TChain.pm (homOfLE (Fin.le_last ((lamF lam).obj j))) (𝟙 Y))
      naturality := fun j k h => by
        change T.U.map (TChain.pm ((lamF lam).map h) (𝟙 Y)) ≫
            T.U.map (TChain.pm (homOfLE (Fin.le_last _)) (𝟙 Y)) =
          T.U.map (TChain.pm (homOfLE (Fin.le_last _)) (𝟙 Y)) ≫ 𝟙 _
        rw [Category.comp_id, T.U_map_pm_comp, Category.comp_id]; rfl }

/-- The suffix column. -/
def suffixCol (Y : C) :
    Column (chainΛ T lam (VChain.const q Y)) (VChain.const (W := V) q ((T.Φ.obj (Fin.last r)).obj Y)) :=
  .fwd (suffixNT T lam Y)

/-- **The unnormalized prism word** `prefix · F_λ(u) · suffix`. -/
def prismWord {X Y : C} (u : HammockWord (W := W) q X Y) :
    HammockWord (W := V) q ((T.Φ.obj 0).obj X) ((T.Φ.obj (Fin.last r)).obj Y) :=
  (((Path.nil.cons (prefixCol T lam X)).comp ((ΛQ T lam).mapPath u)).cons (suffixCol T lam Y))

/-! ### Reductions -/

lemma colΛ_isId {c d : VChain W q} {e : Column c d} (h : Column.IsId e) :
    Column.IsId (colΛ T lam e) := by
  cases h with
  | fwd =>
    have key : ∀ α : (chainΛ T lam c).F ⟶ (chainΛ T lam c).F, α = 𝟙 _ →
        Column.IsId (Column.fwd α : Column (chainΛ T lam c) (chainΛ T lam c)) := by
      rintro α rfl; exact Column.IsId.fwd _
    refine key _ (NatTrans.ext (funext fun j => ?_))
    exact T.U.map_id ((lamF lam).obj j, c.F.obj j)
  | bwd hc =>
    have key : ∀ (β : (chainΛ T lam c).F ⟶ (chainΛ T lam c).F) (hβ : ∀ i, V (β.app i)),
        β = 𝟙 _ → Column.IsId (Column.bwd β hβ : Column (chainΛ T lam c) (chainΛ T lam c)) := by
      rintro β hβ rfl; exact Column.IsId.bwd _ _
    refine key _ _ (NatTrans.ext (funext fun j => ?_))
    exact T.U.map_id ((lamF lam).obj j, c.F.obj j)

lemma colΛ_compFwd {x y z : VChain W q} (α : x.F ⟶ y.F) (α' : y.F ⟶ z.F) :
    (ΛQ T lam).map (Column.compFwd α α' : x ⟶ z) =
      Column.compFwd (F := chainΛ T lam x) (G := chainΛ T lam y) (H := chainΛ T lam z)
        (Functor.whiskerRight (NatTrans.prod' (𝟙 (lamF lam)) α) T.U)
        (Functor.whiskerRight (NatTrans.prod' (𝟙 (lamF lam)) α') T.U) := by
  change Column.fwd _ = Column.fwd _
  congr 1
  refine NatTrans.ext (funext fun j => ?_)
  change T.U.map (TChain.pm (𝟙 _) (α.app j ≫ α'.app j)) =
    T.U.map (TChain.pm (𝟙 _) (α.app j)) ≫ T.U.map (TChain.pm (𝟙 _) (α'.app j))
  rw [T.U_map_pm_comp, Category.comp_id]

lemma colΛ_compBwd {x y z : VChain W q} (β : y.F ⟶ x.F) (hβ : ∀ i, W (β.app i))
    (β' : z.F ⟶ y.F) (hβ' : ∀ i, W (β'.app i)) :
    (ΛQ T lam).map (Column.compBwd β hβ β' hβ' : x ⟶ z) =
      Column.compBwd (F := chainΛ T lam x) (G := chainΛ T lam y) (H := chainΛ T lam z)
        (Functor.whiskerRight (NatTrans.prod' (𝟙 (lamF lam)) β) T.U) (fun j => T.U_mem _ (hβ j))
        (Functor.whiskerRight (NatTrans.prod' (𝟙 (lamF lam)) β') T.U)
        (fun j => T.U_mem _ (hβ' j)) := by
  change Column.bwd _ _ = Column.bwd _ _
  congr 1
  refine NatTrans.ext (funext fun j => ?_)
  change T.U.map (TChain.pm (𝟙 _) (β'.app j ≫ β.app j)) =
    T.U.map (TChain.pm (𝟙 _) (β'.app j)) ≫ T.U.map (TChain.pm (𝟙 _) (β.app j))
  rw [T.U_map_pm_comp, Category.comp_id]

/-- The rows of a prism preserve each reduction. -/
theorem step_Λ {a b : VChain W q} {p p' : Path a b} (h : Step p p') :
    Step ((ΛQ T lam).mapPath p) ((ΛQ T lam).mapPath p') := by
  cases h with
  | compFwd l α α' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    rw [colΛ_compFwd]
    exact Step.compFwd (x := (ΛQ T lam).obj _) (y := (ΛQ T lam).obj _)
      (z := (ΛQ T lam).obj _) _ _ _ _
  | compBwd l β hβ β' hβ' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    rw [colΛ_compBwd]
    exact Step.compBwd (x := (ΛQ T lam).obj _) (y := (ΛQ T lam).obj _)
      (z := (ΛQ T lam).obj _) _ _ _ _ _ _
  | del l e he r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.del _ _ (colΛ_isId T lam he) _

lemma rtg_Λ {a b : VChain W q} {p p' : Path a b} (h : Relation.ReflTransGen Step p p') :
    Relation.ReflTransGen Step ((ΛQ T lam).mapPath p) ((ΛQ T lam).mapPath p') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_Λ T lam hs)

lemma rtg_prismWord {X Y : C} {u u' : HammockWord (W := W) q X Y}
    (h : Relation.ReflTransGen Step u u') :
    Relation.ReflTransGen Step (prismWord T lam u) (prismWord T lam u') := by
  unfold prismWord
  exact reflTransGen_cons (reflTransGen_comp_left (rtg_Λ T lam h) _) _

/-- Normalizing before or after the construction gives the same normal form. -/
theorem norm_prismWord_norm {X Y : C} (u : HammockWord (W := W) q X Y) :
    norm (prismWord T lam (norm u)) = norm (prismWord T lam u) :=
  (norm_eq_of_reflTransGen (rtg_prismWord T lam (reflTransGen_norm u))).symm

/-- **The prism** on a reduced word and a simplex `λ` of `Δ[r]`. -/
noncomputable def prism {X Y : C} (w : RWord W q X Y) :
    RWord V q ((T.Φ.obj 0).obj X) ((T.Φ.obj (Fin.last r)).obj Y) :=
  ⟨norm (prismWord T lam w.1), norm_isReduced _⟩

/-! ### Row operators -/

lemma restrict_ΛQ {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {a b : VChain W q} :
    ∀ (u : Path a b), (restrictQ θ).mapPath ((ΛQ T lam).mapPath u) =
      (ΛQ T (θ ≫ lam)).mapPath ((restrictQ θ).mapPath u)
  | Path.nil => rfl
  | Path.cons u e => by
    simp only [Prefunctor.mapPath_cons]
    rw [restrict_ΛQ θ u]
    cases e <;> rfl

lemma restrict_prismWord {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (u : HammockWord (W := W) q X Y) :
    HammockWord.restrict θ (prismWord T lam u) = prismWord T (θ ≫ lam) (HammockWord.restrict θ u) := by
  unfold prismWord HammockWord.restrict
  erw [Prefunctor.mapPath_cons, Prefunctor.mapPath_comp, restrict_ΛQ]
  rfl

/-- **The prism commutes with all row operators.** -/
theorem prism_restrict {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord W q X Y) : (prism T lam w).restrict θ = prism T (θ ≫ lam) (w.restrict θ) := by
  apply Subtype.ext
  change norm ((restrictQ θ).mapPath (norm (prismWord T lam w.1))) =
    norm (prismWord T (θ ≫ lam) (norm (w.1.restrict θ)))
  rw [norm_restrict_norm, norm_prismWord_norm]
  exact congrArg HammockColumnNormalization.Hammock.norm (restrict_prismWord T lam θ w.1)

/-! ### Generic transport lemmas -/

section Transport

variable {Q : Type*} [Quiver Q] {Q' : Type*} [Quiver Q']

lemma path_cons_heq {a a' b b' c c' : Q} (ha : a = a') (hb : b = b') (hc : c = c')
    {p : Path a b} {p' : Path a' b'} {e : b ⟶ c} {e' : b' ⟶ c'} (hp : HEq p p') (he : HEq e e') :
    HEq (p.cons e) (p'.cons e') := by
  subst ha hb hc; cases hp; cases he; rfl

lemma mapPath_heq (G G' : Q ⥤q Q') (hobj : ∀ x, G.obj x = G'.obj x)
    (hmap : ∀ {x y : Q} (e : x ⟶ y), HEq (G.map e) (G'.map e)) :
    ∀ {a b : Q} (p : Path a b), HEq (G.mapPath p) (G'.mapPath p)
  | a, _, .nil => by
    change HEq (Path.nil : Path (G.obj a) (G.obj a)) (Path.nil : Path (G'.obj a) (G'.obj a))
    rw [hobj a]
  | _, _, .cons p e => path_cons_heq (hobj _) (hobj _) (hobj _) (mapPath_heq G G' hobj hmap p)
      (hmap e)

lemma three_eq {a b b' c c' d : Q} (hb : b = b') (hc : c = c') {x : a ⟶ b} {x' : a ⟶ b'}
    {p : Path b c} {p' : Path b' c'} {y : c ⟶ d} {y' : c' ⟶ d} (hx : HEq x x') (hp : HEq p p')
    (hy : HEq y y') :
    ((Path.nil.cons x).comp p).cons y = ((Path.nil.cons x').comp p').cons y' := by
  subst hb hc; cases hx; cases hp; cases hy; rfl

end Transport

lemma col_fwd_heq {c c' d d' : VChain V q} (hc : c = c') (hd : d = d') (α : c.F ⟶ d.F)
    (α' : c'.F ⟶ d'.F)
    (h : ∀ j, α.app j = eqToHom (by rw [hc]) ≫ α'.app j ≫ eqToHom (by rw [hd])) :
    HEq (Column.fwd α : Column c d) (Column.fwd α' : Column c' d') := by
  subst hc hd
  have : α = α' := NatTrans.ext (funext fun j => by simpa using h j)
  subst this; rfl

lemma col_bwd_heq {c c' d d' : VChain V q} (hc : c = c') (hd : d = d') (β : d.F ⟶ c.F)
    (hβ : ∀ j, V (β.app j)) (β' : d'.F ⟶ c'.F) (hβ' : ∀ j, V (β'.app j))
    (h : ∀ j, β.app j = eqToHom (by rw [hd]) ≫ β'.app j ≫ eqToHom (by rw [hc])) :
    HEq (Column.bwd β hβ : Column c d) (Column.bwd β' hβ' : Column c' d') := by
  subst hc hd
  have : β = β' := NatTrans.ext (funext fun j => by simpa using h j)
  subst this; rfl

/-! ### The vertices of the prism -/

/-- The constant simplex at the vertex `i`. -/
abbrev cst (q : ℕ) (i : Fin (r + 1)) : SimplexCategory.mk q ⟶ SimplexCategory.mk r :=
  SimplexCategory.const _ _ i

variable (i : Fin (r + 1))

/-- In a constant row the construction is literally `F_i` applied entrywise. -/
lemma chainΛ_cst (c : VChain W q) :
    chainΛ T (cst q i) c = chainMap (T.Φ.obj i) (T.rel i) c := by
  apply VChain.ext
  fapply CategoryTheory.Functor.ext
  · intro j; rfl
  · intro j k h
    change T.U.map (TChain.pm ((lamF (cst q i)).map h) (c.F.map h)) =
      𝟙 _ ≫ (T.Φ.obj i).map (c.F.map h) ≫ 𝟙 _
    rw [T.U_map_pm, Category.id_comp, Category.comp_id]
    change (T.Φ.map (𝟙 i)).app _ ≫ _ = _
    rw [T.Φ.map_id, NatTrans.id_app]; exact Category.id_comp _

lemma chainΛ_cst_const (X : C) :
    chainΛ T (cst q i) (VChain.const q X) = VChain.const q ((T.Φ.obj i).obj X) :=
  (chainΛ_cst T i _).trans (chainMap_const _ _ X)

lemma ΛQ_cst_heq {a b : VChain W q} (p : Path a b) :
    HEq ((ΛQ T (cst q i)).mapPath p) ((mapQ (T.Φ.obj i) (T.rel i)).mapPath p) := by
  refine mapPath_heq _ _ (chainΛ_cst T i) (fun {x y} e => ?_) p
  cases e with
  | fwd α =>
    refine col_fwd_heq (chainΛ_cst T i x) (chainΛ_cst T i y) _ _ fun j => ?_
    change T.U.map (TChain.pm (𝟙 _) (α.app j)) = 𝟙 _ ≫ (T.Φ.obj i).map (α.app j) ≫ 𝟙 _
    rw [T.U_map_pm, Category.id_comp, Category.comp_id]
    change (T.Φ.map (𝟙 i)).app _ ≫ _ = _
    rw [T.Φ.map_id, NatTrans.id_app]; exact Category.id_comp _
  | bwd β hβ =>
    refine col_bwd_heq (chainΛ_cst T i x) (chainΛ_cst T i y) _ _ _ _ fun j => ?_
    change T.U.map (TChain.pm (𝟙 _) (β.app j)) = 𝟙 _ ≫ (T.Φ.obj i).map (β.app j) ≫ 𝟙 _
    rw [T.U_map_pm, Category.id_comp, Category.comp_id]
    change (T.Φ.map (𝟙 i)).app _ ≫ _ = _
    rw [T.Φ.map_id, NatTrans.id_app]; exact Category.id_comp _

/-- The composite `F₀ X → F_i X`. -/
abbrev preArrow (X : C) : (T.Φ.obj 0).obj X ⟶ (T.Φ.obj i).obj X :=
  (T.Φ.map (homOfLE (Fin.zero_le i))).app X

/-- The composite `F_i Y → F_r Y`. -/
abbrev sufArrow (Y : C) : (T.Φ.obj i).obj Y ⟶ (T.Φ.obj (Fin.last r)).obj Y :=
  (T.Φ.map (homOfLE (Fin.le_last i))).app Y

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock in
/-- **The vertex formula, unnormalized**: at the vertex `i` the prism word is the single forward
column `F₀ X → F_i X`, followed by `F_i` applied to the word, followed by the single forward column
`F_i Y → F_r Y`. -/
theorem prismWord_cst {X Y : C} (u : HammockWord (W := W) q X Y) :
    prismWord T (cst q i) u =
      ((colWord V q (preArrow T i X)).comp (wordMap (T.Φ.obj i) (T.rel i) u)).comp
        (colWord V q (sufArrow T i Y)) := by
  unfold prismWord colWord wordMap
  refine three_eq (chainΛ_cst_const T i X) (chainΛ_cst_const T i Y) ?_ ?_ ?_
  · refine col_fwd_heq rfl (chainΛ_cst_const T i X) _ _ fun j => ?_
    change T.U.map (TChain.pm _ (𝟙 X)) = 𝟙 _ ≫ (T.Φ.map _).app X ≫ 𝟙 _
    rw [T.U_map_pm, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl
  · exact (ΛQ_cst_heq T i u).trans (Quiver.Path.cast_heq _ _ _).symm
  · refine col_fwd_heq (chainΛ_cst_const T i Y) rfl _ _ fun j => ?_
    change T.U.map (TChain.pm _ (𝟙 Y)) = 𝟙 _ ≫ (T.Φ.map _).app Y ≫ 𝟙 _
    rw [T.U_map_pm, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock in
/-- The reduced single forward column of an arrow, in width `q`. -/
noncomputable def fwdR (q : ℕ) {X Y : D} (f : X ⟶ Y) : RWord V q X Y :=
  ⟨norm (colWord V q f), norm_isReduced _⟩

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock in
lemma fwdR_id (q : ℕ) (X : D) : fwdR (V := V) q (𝟙 X) = RWord.nil q X := by
  apply Subtype.ext
  change norm (colWord V q (𝟙 X)) = Path.nil
  unfold colWord
  rw [norm_cons, norm_nil, CategoryTheory.Functor.map_id]
  exact push_id _ (Column.IsId.fwd _)

/-- **The vertex formula**: at vertex `i` the prism is the map obtained by prefixing the composite
`F₀ X → F_i X`, applying `F_i` to the word (`RWord.map`) and suffixing `F_i Y → F_r Y`. -/
theorem prism_cst {X Y : C} (w : RWord W q X Y) :
    prism T (cst q i) w =
      (fwdR q (preArrow T i X)).comp ((w.map (T.Φ.obj i) (T.rel i)).comp (fwdR q (sufArrow T i Y))) := by
  apply Subtype.ext
  change HammockColumnNormalization.Hammock.norm (prismWord T (cst q i) w.1) =
    HammockColumnNormalization.Hammock.norm ((HammockColumnNormalization.Hammock.norm _).comp
      (HammockColumnNormalization.Hammock.norm ((HammockColumnNormalization.Hammock.norm _).comp (HammockColumnNormalization.Hammock.norm _))))
  rw [norm_comp_norm_left, norm_comp_norm_right, prismWord_cst, Path.comp_assoc]
  refine norm_eq_of_reflTransGen (reflTransGen_comp_left ?_ _)
  exact (reflTransGen_comp_right (reflTransGen_norm _) _).trans
    (reflTransGen_comp_left (reflTransGen_norm _) _)

/-- At the vertex `0` the prefix is an identity column and is deleted. -/
theorem prism_cst_zero {X Y : C} (w : RWord W q X Y) :
    prism T (cst q 0) w = (w.map (T.Φ.obj 0) (T.rel 0)).comp (fwdR q (sufArrow T 0 Y)) := by
  rw [prism_cst]
  have : preArrow T 0 X = 𝟙 _ := by
    change (T.Φ.map (𝟙 0)).app X = _
    rw [T.Φ.map_id, NatTrans.id_app]
  rw [this, fwdR_id, RWord.nil_comp]

/-- At the vertex `r` the suffix is an identity column and is deleted. -/
theorem prism_cst_last {X Y : C} (w : RWord W q X Y) :
    prism T (cst q (Fin.last r)) w =
      (fwdR q (preArrow T (Fin.last r) X)).comp (w.map (T.Φ.obj (Fin.last r)) (T.rel _)) := by
  rw [prism_cst]
  have : sufArrow T (Fin.last r) Y = 𝟙 _ := by
    change (T.Φ.map (𝟙 _)).app Y = _
    rw [T.Φ.map_id, NatTrans.id_app]
  rw [this, fwdR_id, RWord.comp_nil]

/-- **The case `r = 1`**: for `α : F ⇒ G` the prism is a homotopy (an edge in the `Δ[1]`
direction) from `α_Y ∘ H F` (vertex `0`) to `H G ∘ α_X` (vertex `1`). -/
theorem prism_one (T : TChain W V 1) {X Y : C} (w : RWord W q X Y) :
    prism T (cst q 0) w = (w.map (T.Φ.obj 0) (T.rel 0)).comp
        (fwdR q ((T.Φ.map (homOfLE (Fin.zero_le 1))).app Y)) ∧
      prism T (cst q 1) w = (fwdR q ((T.Φ.map (homOfLE (Fin.zero_le 1))).app X)).comp
        (w.map (T.Φ.obj 1) (T.rel 1)) :=
  ⟨prism_cst_zero T w, prism_cst_last T w⟩

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Prism

/-! ### The simplicial map -/

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Prism

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock MonoidalCategory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type u} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative] {r : ℕ}

/-- **The prism `H(C,W)(X,Y) × Δ[r] ⟶ H(D,V)(F₀X, F_rY)`** of a chain (for `C`, `D` in the same
universes, so that both hom simplicial sets live in `SSet.{max u v}`). -/
noncomputable def prismMap (T : TChain W V r) (X Y : C) :
    hom W X Y ⊗ Δ[r] ⟶ hom V ((T.Φ.obj 0).obj X) ((T.Φ.obj (Fin.last r)).obj Y) where
  app n := TypeCat.ofHom fun x =>
    prism T (SSet.stdSimplex.objEquiv x.2 : SimplexCategory.mk n.unop.len ⟶ _) x.1
  naturality n m f := by
    ext x
    exact (prism_restrict T _ f.unop x.1).symm

lemma prismMap_app (T : TChain W V r) (X Y : C) (n : SimplexCategoryᵒᵖ)
    (x : (hom W X Y ⊗ Δ[r]).obj n) :
    (prismMap T X Y).app n x =
      prism T (SSet.stdSimplex.objEquiv x.2 : SimplexCategory.mk n.unop.len ⟶ _) x.1 := rfl

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Prism

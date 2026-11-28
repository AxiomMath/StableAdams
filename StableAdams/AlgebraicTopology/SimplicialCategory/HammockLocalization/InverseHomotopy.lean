module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SimplicialCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked arrows are inverted up to explicit width-one hammocks


For `w : X ⟶ Y` in `W`, let `fw w : X → Y` be its forward column and `bw w : Y → X` its
backward column (reduced width-`0` words of `H(C,W)`).

* `edgeL w`: the width-one hammock with top row `X →1 X ←1 X`, bottom row `X →w Y ←w X` and
  vertical arrows `1, w, 1`; after normalization it is an edge of `H(C,W)(X,X)` from the identity
  (`edgeL_zero`) to `fw w · bw w` (`edgeL_one`).
* `edgeR w`: top row `Y ←w X →w Y`, bottom row `Y ←1 Y →1 Y`, vertical arrows `1, w, 1`; an edge
  of `H(C,W)(Y,Y)` from `bw w · fw w` (`edgeR_zero`) to the identity (`edgeR_one`).
* Post- and precomposition with either column (`post`, `pre`) are simplicial homotopy
  equivalences on every hammock mapping object (explicit homotopies `postHomotopy`,
  `preHomotopy`), hence Kan–Quillen weak equivalences (`isWeakEquivalence_post_fw`, …), with no
  fibrancy assumption.
-/

open CategoryTheory Quiver Simplicial MonoidalCategory Opposite

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-! ### Transport of columns along equal chains -/

section Cast

variable {q : ℕ}

lemma cons_cons_eq {a b b' c : VChain W q} (h : b = b') (e₁ : a ⟶ b) (e₂ : b ⟶ c) :
    (Path.nil.cons e₁).cons e₂ =
      (Path.nil.cons (e₁.cast rfl h)).cons (e₂.cast h rfl) := by
  subst h
  rfl

lemma cons_cons_eq' {a b b' c : VChain W q} (h : b = b') (e₁ : a ⟶ b) (e₂ : b ⟶ c)
    (e₁' : a ⟶ b') (e₂' : b' ⟶ c) (h₁ : e₁.cast rfl h = e₁') (h₂ : e₂.cast h rfl = e₂') :
    (Path.nil.cons e₁).cons e₂ = (Path.nil.cons e₁').cons e₂' := by
  rw [cons_cons_eq h, h₁, h₂]

lemma fwd_cast {a b b' : VChain W q} (h : b = b') (α : a.F ⟶ b.F) :
    Quiver.Hom.cast rfl h (Column.fwd α : a ⟶ b) =
      Column.fwd (α ≫ eqToHom (congrArg VChain.F h)) := by
  subst h
  rw [Quiver.Hom.cast_rfl_rfl]
  simp

lemma bwd_cast {b b' c : VChain W q} (h : b = b') (β : c.F ⟶ b.F) (hβ : ∀ i, W (β.app i))
    (hβ' : ∀ i, W ((β ≫ eqToHom (congrArg VChain.F h)).app i)) :
    Quiver.Hom.cast h rfl (Column.bwd β hβ : b ⟶ c) =
      Column.bwd (β ≫ eqToHom (congrArg VChain.F h)) hβ' := by
  subst h
  rw [Quiver.Hom.cast_rfl_rfl]
  simp

lemma restrictQ_map_fwd {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {a b : VChain W q} (α : a.F ⟶ b.F) :
    (restrictQ θ).map (Column.fwd α : a ⟶ b) =
      (Column.fwd (Functor.whiskerLeft θ.toOrderHom.monotone.functor α) :
        a.restrict θ ⟶ b.restrict θ) := rfl

lemma restrictQ_map_bwd {p : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {a b : VChain W q} (β : b.F ⟶ a.F) (hβ : ∀ i, W (β.app i)) :
    (restrictQ θ).map (Column.bwd β hβ : a ⟶ b) =
      (Column.bwd (Functor.whiskerLeft θ.toOrderHom.monotone.functor β) (fun _ => hβ _) :
        a.restrict θ ⟶ b.restrict θ) := rfl

lemma fwd_cast_src {a a' b : VChain W q} (h : a = a') (α : a.F ⟶ b.F) :
    Quiver.Hom.cast h rfl (Column.fwd α : a ⟶ b) =
      Column.fwd (eqToHom (congrArg VChain.F h).symm ≫ α) := by
  subst h
  rw [Quiver.Hom.cast_rfl_rfl]
  simp

lemma bwd_cast_tgt {a b b' : VChain W q} (h : b = b') (β : b.F ⟶ a.F) (hβ : ∀ i, W (β.app i))
    (hβ' : ∀ i, W ((eqToHom (congrArg VChain.F h).symm ≫ β).app i)) :
    Quiver.Hom.cast rfl h (Column.bwd β hβ : a ⟶ b) =
      Column.bwd (eqToHom (congrArg VChain.F h).symm ≫ β) hβ' := by
  subst h
  rw [Quiver.Hom.cast_rfl_rfl]
  simp

lemma isId_fwd_of {a : VChain W q} {α : a.F ⟶ a.F} (h : ∀ i, α.app i = 𝟙 _) :
    IsId (Column.fwd α : a ⟶ a) := by
  have : α = 𝟙 a.F := NatTrans.ext (funext h)
  subst this
  exact IsId.fwd a

lemma isId_bwd_of {a : VChain W q} {β : a.F ⟶ a.F} (hβ : ∀ i, W (β.app i))
    (h : ∀ i, β.app i = 𝟙 _) : IsId (Column.bwd β hβ : a ⟶ a) := by
  have : β = 𝟙 a.F := NatTrans.ext (funext h)
  subst this
  exact IsId.bwd a _

end Cast

/-! ### The two-row chain of a marked arrow -/

variable {X Y : C}

/-- The width-one vertical chain `X →w Y`. -/
def chain (w : X ⟶ Y) (hw : W w) : VChain W 1 where
  F := ComposableArrows.mk₁ w
  mem {i j} h := by
    have hij := leOfHom h
    fin_cases i <;> fin_cases j
    · rw [Subsingleton.elim h (𝟙 _), CategoryTheory.Functor.map_id]; exact W.id_mem _
    · exact hw
    · exact absurd hij (by decide)
    · rw [Subsingleton.elim h (𝟙 _), CategoryTheory.Functor.map_id]; exact W.id_mem _

lemma chain_restrict_zero (w : X ⟶ Y) (hw : W w) :
    (chain w hw).restrict (SimplexCategory.δ 1) = VChain.const 0 X := by
  refine VChain.ext (CategoryTheory.Functor.ext (fun i => by fin_cases i; rfl) fun i j f => ?_)
  fin_cases i; fin_cases j
  rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]

lemma chain_restrict_one (w : X ⟶ Y) (hw : W w) :
    (chain w hw).restrict (SimplexCategory.δ 0) = VChain.const 0 Y := by
  refine VChain.ext (CategoryTheory.Functor.ext (fun i => by fin_cases i; rfl) fun i j f => ?_)
  fin_cases i; fin_cases j
  rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- `X ⇉ (X →w Y)`: components `1_X, w`. -/
def leftTrans (w : X ⟶ Y) (hw : W w) : (VChain.const (W := W) 1 X).F ⟶ (chain w hw).F :=
  ComposableArrows.homMk₁ (𝟙 X) w (by simp; rfl)

/-- `(X →w Y) ⇉ Y`: components `w, 1_Y`. -/
def rightTrans (w : X ⟶ Y) (hw : W w) : (chain w hw).F ⟶ (VChain.const (W := W) 1 Y).F :=
  ComposableArrows.homMk₁ w (𝟙 Y) (by simp; rfl)

lemma leftTrans_mem (w : X ⟶ Y) (hw : W w) : ∀ i, W ((leftTrans w hw).app i) := by
  intro i
  fin_cases i
  · exact W.id_mem _
  · exact hw

lemma rightTrans_mem (w : X ⟶ Y) (hw : W w) : ∀ i, W ((rightTrans w hw).app i) := by
  intro i
  fin_cases i
  · exact hw
  · exact W.id_mem _

/-! ### The columns and the edges -/

/-- The single backward column of a marked arrow, as a width-`0` word. -/
def singleBwd (w : X ⟶ Y) (hw : W w) : HammockWord (W := W) 0 Y X :=
  Path.nil.cons (Column.bwd ((Functor.const _).map w) (fun _ => hw) :
    VChain.const (W := W) 0 Y ⟶ VChain.const 0 X)

/-- The forward column `fw w : X → Y`, a vertex of `H(C,W)(X,Y)`. -/
noncomputable def fw (w : X ⟶ Y) : RWord W 0 X Y := ⟨norm (singleFwd w), norm_isReduced _⟩

/-- The backward column `bw w : Y → X`, a vertex of `H(C,W)(Y,X)`. -/
noncomputable def bw (w : X ⟶ Y) (hw : W w) : RWord W 0 Y X :=
  ⟨norm (singleBwd w hw), norm_isReduced _⟩

/-- The width-one hammock `X →1 X ←1 X` over `X →w Y ←w X`. -/
def wordL (w : X ⟶ Y) (hw : W w) : HammockWord (W := W) 1 X X :=
  (Path.nil.cons (Column.fwd (leftTrans w hw) : VChain.const 1 X ⟶ chain w hw)).cons
    (Column.bwd (leftTrans w hw) (leftTrans_mem w hw) : chain w hw ⟶ VChain.const 1 X)

/-- The width-one hammock `Y ←w X →w Y` over `Y ←1 Y →1 Y`. -/
def wordR (w : X ⟶ Y) (hw : W w) : HammockWord (W := W) 1 Y Y :=
  (Path.nil.cons (Column.bwd (rightTrans w hw) (rightTrans_mem w hw) :
      VChain.const 1 Y ⟶ chain w hw)).cons
    (Column.fwd (rightTrans w hw) : chain w hw ⟶ VChain.const 1 Y)

/-- The edge of `H(C,W)(X,X)` from the identity to `fw · bw`. -/
noncomputable def edgeL (w : X ⟶ Y) (hw : W w) : RWord W 1 X X :=
  ⟨norm (wordL w hw), norm_isReduced _⟩

/-- The edge of `H(C,W)(Y,Y)` from `bw · fw` to the identity. -/
noncomputable def edgeR (w : X ⟶ Y) (hw : W w) : RWord W 1 Y Y :=
  ⟨norm (wordR w hw), norm_isReduced _⟩

lemma norm_two_id {a : VChain W 0} {e₁ e₂ : a ⟶ a} (h₁ : IsId e₁) (h₂ : IsId e₂) :
    norm ((Path.nil.cons e₁).cons e₂) = Path.nil := by
  rw [norm_cons, norm_cons, norm_nil, push_id _ h₁, push_id _ h₂]

lemma nil_restrict {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : C) :
    (RWord.nil (W := W) q X).restrict θ = RWord.nil p X := rfl

/-- Vertex `0` of `edgeL` is the identity. -/
theorem edgeL_zero (w : X ⟶ Y) (hw : W w) :
    (edgeL w hw).restrict (SimplexCategory.δ 1) = RWord.nil 0 X := by
  apply Subtype.ext
  change norm ((restrictQ (SimplexCategory.δ 1)).mapPath (norm (wordL w hw))) = Path.nil
  rw [norm_restrict_norm]
  -- restrict, then move the middle chain to the constant chain
  have h : (restrictQ (SimplexCategory.δ 1)).obj (chain w hw) = VChain.const 0 X :=
    chain_restrict_zero (W := W) w hw
  unfold wordL
  simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
  rw [cons_cons_eq h]
  rw [restrictQ_map_fwd, restrictQ_map_bwd]
  erw [fwd_cast, bwd_cast (hβ' := ?_)]
  · refine norm_two_id (isId_fwd_of fun i => ?_) (isId_bwd_of _ fun i => ?_)
    · fin_cases i
      erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id]
      rfl
    · fin_cases i
      erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id]
      rfl
  · intro i
    fin_cases i
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id]
    exact W.id_mem X

lemma singleFwd_comp_singleBwd (w : X ⟶ Y) (hw : W w) :
    (singleFwd (W := W) w).comp (singleBwd w hw) =
      (Path.nil.cons (Column.fwd ((Functor.const _).map w) :
        VChain.const (W := W) 0 X ⟶ VChain.const 0 Y)).cons
        (Column.bwd ((Functor.const _).map w) (fun _ => hw) :
          VChain.const (W := W) 0 Y ⟶ VChain.const 0 X) := rfl

/-- Vertex `1` of `edgeL` is `fw w · bw w`. -/
theorem edgeL_one (w : X ⟶ Y) (hw : W w) :
    (edgeL w hw).restrict (SimplexCategory.δ 0) = (fw w).comp (bw w hw) := by
  apply Subtype.ext
  change norm ((restrictQ (SimplexCategory.δ 0)).mapPath (norm (wordL w hw))) =
    norm ((norm (singleFwd w)).comp (norm (singleBwd w hw)))
  rw [norm_restrict_norm, norm_comp_norm_left, norm_comp_norm_right, singleFwd_comp_singleBwd]
  congr 1
  have h : (restrictQ (SimplexCategory.δ 0)).obj (chain w hw) = VChain.const 0 Y :=
    chain_restrict_one (W := W) w hw
  unfold wordL
  simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
  refine cons_cons_eq' h _ _ _ _ ?_ ?_
  · rw [restrictQ_map_fwd]
    erw [fwd_cast]
    congr 1
    refine NatTrans.ext (funext fun i => ?_)
    fin_cases i
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id]
    rfl
  · rw [restrictQ_map_bwd]
    erw [bwd_cast (hβ' := fun i => by
      fin_cases i
      erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id]; exact hw)]
    congr 1
    refine NatTrans.ext (funext fun i => ?_)
    fin_cases i
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.comp_id]
    rfl

lemma singleBwd_comp_singleFwd (w : X ⟶ Y) (hw : W w) :
    (singleBwd (W := W) w hw).comp (singleFwd w) =
      (Path.nil.cons (Column.bwd ((Functor.const _).map w) (fun _ => hw) :
          VChain.const (W := W) 0 Y ⟶ VChain.const 0 X)).cons
        (Column.fwd ((Functor.const _).map w) :
          VChain.const (W := W) 0 X ⟶ VChain.const 0 Y) := rfl

/-- Vertex `0` of `edgeR` is `bw w · fw w`. -/
theorem edgeR_zero (w : X ⟶ Y) (hw : W w) :
    (edgeR w hw).restrict (SimplexCategory.δ 1) = (bw w hw).comp (fw w) := by
  apply Subtype.ext
  change norm ((restrictQ (SimplexCategory.δ 1)).mapPath (norm (wordR w hw))) =
    norm ((norm (singleBwd w hw)).comp (norm (singleFwd w)))
  rw [norm_restrict_norm, norm_comp_norm_left, norm_comp_norm_right, singleBwd_comp_singleFwd]
  congr 1
  have h : (restrictQ (SimplexCategory.δ 1)).obj (chain w hw) = VChain.const 0 X :=
    chain_restrict_zero (W := W) w hw
  unfold wordR
  simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
  refine cons_cons_eq' h _ _ _ _ ?_ ?_
  · rw [restrictQ_map_bwd]
    erw [bwd_cast_tgt (hβ' := fun i => by
      fin_cases i
      erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]; exact hw)]
    congr 1
    refine NatTrans.ext (funext fun i => ?_)
    fin_cases i
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
    rfl
  · rw [restrictQ_map_fwd]
    erw [fwd_cast_src]
    congr 1
    refine NatTrans.ext (funext fun i => ?_)
    fin_cases i
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
    rfl

/-- Vertex `1` of `edgeR` is the identity. -/
theorem edgeR_one (w : X ⟶ Y) (hw : W w) :
    (edgeR w hw).restrict (SimplexCategory.δ 0) = RWord.nil 0 Y := by
  apply Subtype.ext
  change norm ((restrictQ (SimplexCategory.δ 0)).mapPath (norm (wordR w hw))) = Path.nil
  rw [norm_restrict_norm]
  have h : (restrictQ (SimplexCategory.δ 0)).obj (chain w hw) = VChain.const 0 Y :=
    chain_restrict_one (W := W) w hw
  unfold wordR
  simp only [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
  rw [cons_cons_eq h, restrictQ_map_fwd, restrictQ_map_bwd]
  erw [fwd_cast_src, bwd_cast_tgt (hβ' := ?_)]
  · refine norm_two_id (isId_bwd_of _ fun i => ?_) (isId_fwd_of fun i => ?_)
    · fin_cases i
      erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
      rfl
    · fin_cases i
      erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
      rfl
  · intro i
    fin_cases i
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp]
    exact W.id_mem Y

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

/-! ### Pre- and postcomposition, and their homotopies -/

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- The unique map `[q] → [0]`. -/
abbrev toZero (q : ℕ) : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.const _ _ 0

lemma comp_toZero {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    θ ≫ toZero q = toZero p := by
  ext : 3
  exact Subsingleton.elim _ _

/-- The degenerate width-`q` copy of a vertex. -/
noncomputable def deg {X Y : C} (v : RWord W 0 X Y) (q : ℕ) : RWord W q X Y :=
  v.restrict (toZero q)

lemma deg_restrict {X Y : C} (v : RWord W 0 X Y) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) : (deg v q).restrict θ = deg v p := by
  rw [deg, ← RWord.restrict_comp, comp_toZero]
  rfl

lemma deg_zero {X Y : C} (v : RWord W 0 X Y) : deg v 0 = v := by
  rw [deg, show toZero 0 = 𝟙 _ from by ext : 3; exact Subsingleton.elim _ _]
  exact RWord.restrict_id v

lemma deg_comp {X Y Z : C} (v : RWord W 0 X Y) (v' : RWord W 0 Y Z) (q : ℕ) :
    deg (v.comp v') q = (deg v q).comp (deg v' q) :=
  RWord.restrict_comp_word _ v v'

lemma deg_nil (X : C) (q : ℕ) : deg (RWord.nil (W := W) 0 X) q = RWord.nil q X := rfl

lemma post_nat {X Y Z : C} (v : RWord W 0 X Y) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (u : RWord W q Z X) :
    (u.restrict θ).comp (deg v p) = (u.comp (deg v q)).restrict θ := by
  rw [RWord.restrict_comp_word, deg_restrict]

lemma pre_nat {X Y Z : C} (v : RWord W 0 X Y) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (u : RWord W q Y Z) :
    (deg v p).comp (u.restrict θ) = ((deg v q).comp u).restrict θ := by
  rw [RWord.restrict_comp_word, deg_restrict]

lemma postH_nat {X Z : C} (e : RWord W 1 X X) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (u : RWord W q Z X)
    (s : SimplexCategory.mk q ⟶ SimplexCategory.mk 1) :
    (u.restrict θ).comp (e.restrict (θ ≫ s)) = (u.comp (e.restrict s)).restrict θ := by
  rw [RWord.restrict_comp_word, ← RWord.restrict_comp]

lemma preH_nat {X Z : C} (e : RWord W 1 X X) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (u : RWord W q X Z)
    (s : SimplexCategory.mk q ⟶ SimplexCategory.mk 1) :
    (e.restrict (θ ≫ s)).comp (u.restrict θ) = ((e.restrict s).comp u).restrict θ := by
  rw [RWord.restrict_comp_word, ← RWord.restrict_comp]

/-- **Postcomposition** with a vertex `v : X → Y`, on `H(C,W)(Z, X)`. -/
noncomputable def post {X Y : C} (v : RWord W 0 X Y) (Z : C) : hom W Z X ⟶ hom W Z Y where
  app n := TypeCat.ofHom fun u => RWord.comp (q := n.unop.len) u (deg v n.unop.len)
  naturality n m f := by
    ext u
    exact post_nat v f.unop u

/-- **Precomposition** with a vertex `v : X → Y`, on `H(C,W)(Y, Z)`. -/
noncomputable def pre {X Y : C} (v : RWord W 0 X Y) (Z : C) : hom W Y Z ⟶ hom W X Z where
  app n := TypeCat.ofHom fun u => RWord.comp (q := n.unop.len) (deg v n.unop.len) u
  naturality n m f := by
    ext u
    exact pre_nat v f.unop u

lemma post_nil (X Z : C) : post (RWord.nil (W := W) 0 X) Z = 𝟙 _ := by
  ext n u
  exact RWord.comp_nil _

lemma post_comp {X Y Y' : C} (v : RWord W 0 X Y) (v' : RWord W 0 Y Y') (Z : C) :
    post (v.comp v') Z = post v Z ≫ post v' Z := by
  ext n u
  exact (congrArg _ (deg_comp v v' _)).trans (RWord.comp_assoc _ _ _).symm

lemma pre_nil (X Z : C) : pre (RWord.nil (W := W) 0 X) Z = 𝟙 _ := by
  ext n u
  exact RWord.nil_comp _

lemma pre_comp {X Y Y' : C} (v : RWord W 0 X Y) (v' : RWord W 0 Y Y') (Z : C) :
    pre (v.comp v') Z = pre v' Z ≫ pre v Z := by
  ext n u
  exact (congrArg (fun t => RWord.comp t _) (deg_comp v v' _)).trans (RWord.comp_assoc _ _ _)

/-- The `n`-simplex of `Δ[1]`, as an ordinal map. -/
abbrev simp1.{w} {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{w}).obj n) :
    SimplexCategory.mk n.unop.len ⟶ SimplexCategory.mk 1 :=
  SSet.stdSimplex.objEquiv s

/-- The homotopy obtained by postcomposing with an edge `e` of `H(C,W)(X,X)`. -/
noncomputable def postH {X : C} (e : RWord W 1 X X) (Z : C) : hom W Z X ⊗ Δ[1] ⟶ hom W Z X where
  app n := TypeCat.ofHom fun p => RWord.comp (q := n.unop.len) p.1 (e.restrict (simp1 p.2))
  naturality n m f := by
    ext ⟨u, s⟩
    exact postH_nat e f.unop u (simp1 s)

/-- The homotopy obtained by precomposing with an edge `e` of `H(C,W)(X,X)`. -/
noncomputable def preH {X : C} (e : RWord W 1 X X) (Z : C) : hom W X Z ⊗ Δ[1] ⟶ hom W X Z where
  app n := TypeCat.ofHom fun p => RWord.comp (q := n.unop.len) (e.restrict (simp1 p.2)) p.1
  naturality n m f := by
    ext ⟨u, s⟩
    exact preH_nat e f.unop u (simp1 s)

lemma simp1_ι₀.{w} {K : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : K.obj n) :
    simp1 (SSet.ι₀.app n x).2 = toZero n.unop.len ≫ SimplexCategory.δ 1 := by
  ext i : 3
  rfl

lemma simp1_ι₁.{w} {K : SSet.{w}} {n : SimplexCategoryᵒᵖ} (x : K.obj n) :
    simp1 (SSet.ι₁.app n x).2 = toZero n.unop.len ≫ SimplexCategory.δ 0 := by
  ext i : 3
  rfl

lemma ι₀_postH {X : C} (e : RWord W 1 X X) (Z : C) :
    SSet.ι₀ ≫ postH e Z = post (e.restrict (SimplexCategory.δ 1)) Z := by
  ext n u
  exact congrArg (RWord.comp _) ((congrArg e.restrict (simp1_ι₀ u)).trans
    (RWord.restrict_comp _ _ e))

lemma ι₁_postH {X : C} (e : RWord W 1 X X) (Z : C) :
    SSet.ι₁ ≫ postH e Z = post (e.restrict (SimplexCategory.δ 0)) Z := by
  ext n u
  exact congrArg (RWord.comp _) ((congrArg e.restrict (simp1_ι₁ u)).trans
    (RWord.restrict_comp _ _ e))

lemma ι₀_preH {X : C} (e : RWord W 1 X X) (Z : C) :
    SSet.ι₀ ≫ preH e Z = pre (e.restrict (SimplexCategory.δ 1)) Z := by
  ext n u
  exact congrArg (fun t => RWord.comp t _) ((congrArg e.restrict (simp1_ι₀ u)).trans
    (RWord.restrict_comp _ _ e))

lemma ι₁_preH {X : C} (e : RWord W 1 X X) (Z : C) :
    SSet.ι₁ ≫ preH e Z = pre (e.restrict (SimplexCategory.δ 0)) Z := by
  ext n u
  exact congrArg (fun t => RWord.comp t _) ((congrArg e.restrict (simp1_ι₁ u)).trans
    (RWord.restrict_comp _ _ e))

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

/-! ### Homotopy equivalences and weak equivalences -/

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {X Y : C} (w : X ⟶ Y) (hw : W w) (Z : C)

lemma toTop_comp_hom.{w} {A B D : SSet.{w}} (f : A ⟶ B) (g : B ⟶ D) :
    (SSet.toTop.map g).hom.comp (SSet.toTop.map f).hom = (SSet.toTop.map (f ≫ g)).hom := by
  rw [Functor.map_comp, TopCat.hom_comp]

lemma toTop_id_hom.{w} (A : SSet.{w}) :
    ContinuousMap.id (SSet.toTop.obj A) = (SSet.toTop.map (𝟙 A)).hom := by
  rw [CategoryTheory.Functor.map_id, TopCat.hom_id]

/-- `1 ≃ fw · bw` after postcomposition (the edge `edgeL`). -/
theorem homotopic_post_fw_bw :
    (SSet.toTop.map (𝟙 (hom W Z X))).hom.Homotopic
      (SSet.toTop.map (post (fw w) Z ≫ post (bw w hw) Z)).hom :=
  KanQuillen.homotopic_of_homotopy (postH (edgeL w hw) Z)
    (by rw [ι₀_postH, edgeL_zero, post_nil]) (by rw [ι₁_postH, edgeL_one, post_comp])

/-- `bw · fw ≃ 1` after postcomposition (the edge `edgeR`). -/
theorem homotopic_post_bw_fw :
    (SSet.toTop.map (post (bw w hw) Z ≫ post (fw w) Z)).hom.Homotopic
      (SSet.toTop.map (𝟙 (hom W Z Y))).hom :=
  KanQuillen.homotopic_of_homotopy (postH (edgeR w hw) Z)
    (by rw [ι₀_postH, edgeR_zero, post_comp]) (by rw [ι₁_postH, edgeR_one, post_nil])

/-- `1 ≃ fw · bw` after precomposition. -/
theorem homotopic_pre_fw_bw :
    (SSet.toTop.map (𝟙 (hom W X Z))).hom.Homotopic
      (SSet.toTop.map (pre (bw w hw) Z ≫ pre (fw w) Z)).hom :=
  KanQuillen.homotopic_of_homotopy (preH (edgeL w hw) Z)
    (by rw [ι₀_preH, edgeL_zero, pre_nil]) (by rw [ι₁_preH, edgeL_one, pre_comp])

/-- `bw · fw ≃ 1` after precomposition. -/
theorem homotopic_pre_bw_fw :
    (SSet.toTop.map (pre (fw w) Z ≫ pre (bw w hw) Z)).hom.Homotopic
      (SSet.toTop.map (𝟙 (hom W Y Z))).hom :=
  KanQuillen.homotopic_of_homotopy (preH (edgeR w hw) Z)
    (by rw [ι₀_preH, edgeR_zero, pre_comp]) (by rw [ι₁_preH, edgeR_one, pre_nil])

/-- **Postcomposition with the forward column is a homotopy equivalence**, with homotopy inverse
postcomposition with the backward column. -/
noncomputable def postEquiv :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (hom W Z X)) (SSet.toTop.obj (hom W Z Y)) where
  toFun := (SSet.toTop.map (post (fw w) Z)).hom
  invFun := (SSet.toTop.map (post (bw w hw) Z)).hom
  left_inv := by
    rw [toTop_comp_hom, toTop_id_hom]
    exact (homotopic_post_fw_bw w hw Z).symm
  right_inv := by
    rw [toTop_comp_hom, toTop_id_hom]
    exact homotopic_post_bw_fw w hw Z

/-- **Precomposition with the forward column is a homotopy equivalence**, with homotopy inverse
precomposition with the backward column. -/
noncomputable def preEquiv :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (hom W Y Z)) (SSet.toTop.obj (hom W X Z)) where
  toFun := (SSet.toTop.map (pre (fw w) Z)).hom
  invFun := (SSet.toTop.map (pre (bw w hw) Z)).hom
  left_inv := by
    rw [toTop_comp_hom, toTop_id_hom]
    exact homotopic_pre_bw_fw w hw Z
  right_inv := by
    rw [toTop_comp_hom, toTop_id_hom]
    exact (homotopic_pre_fw_bw w hw Z).symm

include hw in
theorem isWeakEquivalence_post_fw : SSetW.IsWeakEquivalence (post (W := W) (fw w) Z) :=
  IsWeakHomotopyEquivalence.of_homotopyEquiv (postEquiv w hw Z)

include hw in
theorem isWeakEquivalence_pre_fw : SSetW.IsWeakEquivalence (pre (W := W) (fw w) Z) :=
  IsWeakHomotopyEquivalence.of_homotopyEquiv (preEquiv w hw Z)

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

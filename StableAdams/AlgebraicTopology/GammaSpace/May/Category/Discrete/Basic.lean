module

public import StableAdams.CategoryTheory.Monoidal.Permutative.StrictPermCat
public import Mathlib.Data.Finset.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The forward May category of a strict permutative category

The forward May category, at the level of sets. For a strict permutative
category `𝒜` (arrow presentation) and the finite pointed set `{0, 1, …, n}` (pointed subsets are
identified with their nonzero parts `S ⊆ Fin n`):

* an object is a family `a_S` with forward isomorphisms `i_{S,T} : a_{S ∪ T} ⟶ a_S ⊗ a_T` for
  disjoint `S, T`, with `a_∅` the unit, identity empty-part comparisons, and, composing left to
  right, `i_{R∪S,T}(i_{R,S} ⊗ 1) = i_{R,S∪T}(1 ⊗ i_{S,T})` and `i_{S,T} σ(a_S, a_T) = i_{T,S}`;
* an arrow `a ⟶ b` is a family `α_S : a_S ⟶ b_S` with `α_∅ = 1` and
  `i_{S,T}(α_S ⊗ α_T) = α_{S∪T} j_{S,T}`; both endpoint families are retained;
* composition and identities are componentwise.
-/

universe u

namespace StableAdams.AlgebraicPermutativeCategories

namespace StrictPermCat

variable (𝒜 : StrictPermCat.{u})

lemma comp_eq {f f' g g' : 𝒜.Mor} (hf : f = f') (hg : g = g') (h : 𝒜.tgt f = 𝒜.src g) :
    𝒜.comp f g h = 𝒜.comp f' g' (hf ▸ hg ▸ h) := by
  subst hf hg; rfl

/-- An arrow is invertible. -/
def IsIsoMor (f : 𝒜.Mor) : Prop :=
  ∃ (g : 𝒜.Mor) (h₁ : 𝒜.tgt f = 𝒜.src g) (h₂ : 𝒜.tgt g = 𝒜.src f),
    𝒜.comp f g h₁ = 𝒜.ident (𝒜.src f) ∧ 𝒜.comp g f h₂ = 𝒜.ident (𝒜.src g)

end StrictPermCat

variable (𝒜 : StrictPermCat.{u}) (n : ℕ)

open StrictPermCat

/-- Objects of the forward May category `𝒜(n)`. -/
structure MayOb where
  /-- the subset objects `a_S` -/
  a : Finset (Fin n) → 𝒜.Ob
  /-- the forward comparisons `i_{S,T} : a_{S ∪ T} ⟶ a_S ⊗ a_T` -/
  i : (S T : Finset (Fin n)) → Disjoint S T → 𝒜.Mor
  src_i : ∀ S T h, 𝒜.src (i S T h) = a (S ∪ T)
  tgt_i : ∀ S T h, 𝒜.tgt (i S T h) = 𝒜.tensorOb (a S) (a T)
  a_empty : a ∅ = 𝒜.unit
  i_empty_left : ∀ T, i ∅ T (Finset.disjoint_empty_left T) = 𝒜.ident (a T)
  i_empty_right : ∀ S, i S ∅ (Finset.disjoint_empty_right S) = 𝒜.ident (a S)
  iso_i : ∀ S T h, 𝒜.IsIsoMor (i S T h)
  coh : ∀ (R S T : Finset (Fin n)) (hRS : Disjoint R S) (hRT : Disjoint R T) (hST : Disjoint S T),
    𝒜.comp (i (R ∪ S) T (Finset.disjoint_union_left.mpr ⟨hRT, hST⟩))
        (𝒜.tensorMor (i R S hRS) (𝒜.ident (a T)))
        (by rw [tgt_i, 𝒜.src_tensor, src_i, 𝒜.src_ident]) =
      𝒜.comp (i R (S ∪ T) (Finset.disjoint_union_right.mpr ⟨hRS, hRT⟩))
        (𝒜.tensorMor (𝒜.ident (a R)) (i S T hST))
        (by rw [tgt_i, 𝒜.src_tensor, src_i, 𝒜.src_ident])
  symm_i : ∀ S T (h : Disjoint S T),
    𝒜.comp (i S T h) (𝒜.sym (a S) (a T)) (by rw [tgt_i, 𝒜.src_sym]) = i T S h.symm

variable {𝒜 n}

/-- Arrows of the forward May category between two objects. -/
structure MayHom (a b : MayOb 𝒜 n) where
  /-- the components `α_S : a_S ⟶ b_S` -/
  α : Finset (Fin n) → 𝒜.Mor
  src_α : ∀ S, 𝒜.src (α S) = a.a S
  tgt_α : ∀ S, 𝒜.tgt (α S) = b.a S
  α_empty : α ∅ = 𝒜.ident 𝒜.unit
  nat : ∀ S T (h : Disjoint S T),
    𝒜.comp (a.i S T h) (𝒜.tensorMor (α S) (α T)) (by rw [a.tgt_i, 𝒜.src_tensor, src_α, src_α]) =
      𝒜.comp (α (S ∪ T)) (b.i S T h) (by rw [tgt_α, b.src_i])

namespace MayHom

variable {a b c : MayOb 𝒜 n}

@[ext] lemma ext {f g : MayHom a b} (h : f.α = g.α) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity arrow. -/
def id (a : MayOb 𝒜 n) : MayHom a a where
  α S := 𝒜.ident (a.a S)
  src_α S := 𝒜.src_ident _
  tgt_α S := 𝒜.tgt_ident _
  α_empty := by rw [a.a_empty]
  nat S T h := by
    have e1 := 𝒜.tensor_ident (a.a S) (a.a T)
    rw [𝒜.comp_eq rfl e1, 𝒜.comp_eq rfl rfl]
    · have := 𝒜.comp_ident (a.i S T h)
      rw [𝒜.comp_eq rfl (congrArg 𝒜.ident (a.tgt_i S T h))] at this
      rw [this]
      have := 𝒜.ident_comp (a.i S T h)
      rw [𝒜.comp_eq (congrArg 𝒜.ident (a.src_i S T h)) rfl] at this
      exact this.symm

/-- The componentwise composite. -/
def comp (f : MayHom a b) (g : MayHom b c) : MayHom a c where
  α S := 𝒜.comp (f.α S) (g.α S) (by rw [f.tgt_α, g.src_α])
  src_α S := by rw [𝒜.src_comp, f.src_α]
  tgt_α S := by rw [𝒜.tgt_comp, g.tgt_α]
  α_empty := by
    rw [𝒜.comp_eq f.α_empty g.α_empty]
    have := 𝒜.comp_ident (𝒜.ident 𝒜.unit)
    rw [𝒜.comp_eq rfl (congrArg 𝒜.ident (𝒜.tgt_ident _))] at this
    exact this
  nat S T h := by
    rw [𝒜.comp_eq rfl (𝒜.tensor_comp _ _ _ _ _ _)]
    rw [← 𝒜.assoc _ _ _ (by rw [a.tgt_i, 𝒜.src_tensor, f.src_α, f.src_α]) (by
      rw [𝒜.tgt_tensor, 𝒜.src_tensor, f.tgt_α, f.tgt_α, g.src_α, g.src_α])]
    rw [𝒜.comp_eq (f.nat S T h) rfl, 𝒜.assoc _ _ _ (by rw [f.tgt_α, b.src_i])
      (by rw [b.tgt_i, 𝒜.src_tensor, g.src_α, g.src_α]), 𝒜.comp_eq rfl (g.nat S T h),
      ← 𝒜.assoc _ _ _ (by rw [f.tgt_α, g.src_α]) (by rw [g.tgt_α, c.src_i])]

/-- Transport of the source along an equality of objects. -/
def castL {b' : MayOb 𝒜 n} (h : b = b') (g : MayHom b' c) : MayHom b c := by
  subst h; exact g

@[simp] lemma castL_α {b' : MayOb 𝒜 n} (h : b = b') (g : MayHom b' c) : (castL h g).α = g.α := by
  subst h; rfl

end MayHom

variable (𝒜 n)

/-- Arrows of `𝒜(n)` with both endpoint families retained. -/
structure MayMor : Type u where
  /-- the source object -/
  src : MayOb 𝒜 n
  /-- the target object -/
  tgt : MayOb 𝒜 n
  /-- the arrow components -/
  hom : MayHom src tgt

/-- Set level: the forward May category `𝒜(n)` in the
arrow presentation. -/
abbrev mayCat : ArrowCatP.{u} where
  Ob := MayOb 𝒜 n
  Mor := MayMor 𝒜 n
  src f := f.src
  tgt f := f.tgt
  ident a := ⟨a, a, MayHom.id a⟩
  comp f g h := ⟨f.src, g.tgt, MayHom.comp f.hom (MayHom.castL h g.hom)⟩
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  ident_comp f := by
    obtain ⟨a, b, f⟩ := f
    refine MayMor.mk.injEq _ _ _ _ _ _ ▸ ⟨rfl, rfl, heq_of_eq (MayHom.ext ?_)⟩
    funext S
    show 𝒜.comp (𝒜.ident (a.a S)) (f.α S) _ = f.α S
    have := 𝒜.ident_comp (f.α S)
    rwa [𝒜.comp_eq (congrArg 𝒜.ident (f.src_α S)) rfl] at this
  comp_ident f := by
    obtain ⟨a, b, f⟩ := f
    refine MayMor.mk.injEq _ _ _ _ _ _ ▸ ⟨rfl, rfl, heq_of_eq (MayHom.ext ?_)⟩
    funext S
    show 𝒜.comp (f.α S) (𝒜.ident (b.a S)) _ = f.α S
    have := 𝒜.comp_ident (f.α S)
    rwa [𝒜.comp_eq rfl (congrArg 𝒜.ident (f.tgt_α S))] at this
  assoc f g k h₁ h₂ := by
    obtain ⟨a, b, f⟩ := f
    obtain ⟨b', c, g⟩ := g
    obtain ⟨c', d, k⟩ := k
    cases h₁
    cases h₂
    refine MayMor.mk.injEq _ _ _ _ _ _ ▸ ⟨rfl, rfl, heq_of_eq (MayHom.ext ?_)⟩
    funext S
    simp only [MayHom.comp, MayHom.castL_α]
    exact 𝒜.assoc _ _ _ _ _

/-! ### Strict functors -/

/-- A strict symmetric monoidal functor between strict permutative categories. -/
structure StrictPermFunctor (𝒜 𝒜' : StrictPermCat.{u}) where
  obj : 𝒜.Ob → 𝒜'.Ob
  map : 𝒜.Mor → 𝒜'.Mor
  map_src : ∀ f, 𝒜'.src (map f) = obj (𝒜.src f)
  map_tgt : ∀ f, 𝒜'.tgt (map f) = obj (𝒜.tgt f)
  map_ident : ∀ a, map (𝒜.ident a) = 𝒜'.ident (obj a)
  map_comp : ∀ f g (h : 𝒜.tgt f = 𝒜.src g),
    map (𝒜.comp f g h) = 𝒜'.comp (map f) (map g) (by rw [map_tgt, h, map_src])
  obj_unit : obj 𝒜.unit = 𝒜'.unit
  obj_tensor : ∀ a b, obj (𝒜.tensorOb a b) = 𝒜'.tensorOb (obj a) (obj b)
  map_tensor : ∀ f g, map (𝒜.tensorMor f g) = 𝒜'.tensorMor (map f) (map g)
  map_sym : ∀ a b, map (𝒜.sym a b) = 𝒜'.sym (obj a) (obj b)

namespace StrictPermFunctor

/-- Composition of strict functors. -/
def comp {𝒜 𝒜' 𝒜'' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜') (G : StrictPermFunctor 𝒜' 𝒜'') :
    StrictPermFunctor 𝒜 𝒜'' where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_src f := by rw [G.map_src, F.map_src]
  map_tgt f := by rw [G.map_tgt, F.map_tgt]
  map_ident a := by rw [F.map_ident, G.map_ident]
  map_comp f g h := by rw [F.map_comp, G.map_comp]
  obj_unit := by rw [F.obj_unit, G.obj_unit]
  obj_tensor a b := by rw [F.obj_tensor, G.obj_tensor]
  map_tensor f g := by rw [F.map_tensor, G.map_tensor]
  map_sym a b := by rw [F.map_sym, G.map_sym]

variable {𝒜 𝒜' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜')

lemma map_isIso {f : 𝒜.Mor} (hf : 𝒜.IsIsoMor f) : 𝒜'.IsIsoMor (F.map f) := by
  obtain ⟨g, h₁, h₂, e₁, e₂⟩ := hf
  refine ⟨F.map g, by rw [F.map_tgt, h₁, F.map_src], by rw [F.map_tgt, h₂, F.map_src], ?_, ?_⟩
  · rw [← F.map_comp f g h₁, e₁, F.map_ident, F.map_src]
  · rw [← F.map_comp g f h₂, e₂, F.map_ident, F.map_src]

end StrictPermFunctor

namespace MayOb

variable {𝒜 𝒜' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜')

/-- A strict functor acts on May objects. -/
def map (a : MayOb 𝒜 n) : MayOb 𝒜' n where
  a S := F.obj (a.a S)
  i S T h := F.map (a.i S T h)
  src_i S T h := by rw [F.map_src, a.src_i]
  tgt_i S T h := by rw [F.map_tgt, a.tgt_i, F.obj_tensor]
  a_empty := by rw [a.a_empty, F.obj_unit]
  i_empty_left T := by rw [a.i_empty_left, F.map_ident]
  i_empty_right S := by rw [a.i_empty_right, F.map_ident]
  iso_i S T h := F.map_isIso (a.iso_i S T h)
  coh R S T hRS hRT hST := by
    have := congrArg F.map (a.coh R S T hRS hRT hST)
    rw [F.map_comp, F.map_comp, 𝒜'.comp_eq rfl (F.map_tensor _ _), 𝒜'.comp_eq rfl (F.map_tensor _ _)] at this
    rw [𝒜'.comp_eq rfl (congrArg (𝒜'.tensorMor _) (F.map_ident _)).symm,
      𝒜'.comp_eq rfl (congrArg (𝒜'.tensorMor · _) (F.map_ident _)).symm]
    exact this
  symm_i S T h := by
    have := congrArg F.map (a.symm_i S T h)
    rw [F.map_comp, 𝒜'.comp_eq rfl (F.map_sym _ _)] at this
    exact this

@[simp] lemma map_a (a : MayOb 𝒜 n) (S : Finset (Fin n)) : (a.map n F).a S = F.obj (a.a S) := rfl

@[simp] lemma map_i (a : MayOb 𝒜 n) (S T : Finset (Fin n)) (h : Disjoint S T) :
    (a.map n F).i S T h = F.map (a.i S T h) := rfl

lemma ext' {a b : MayOb 𝒜 n} (ha : a.a = b.a) (hi : ∀ S T h, a.i S T h = b.i S T h) : a = b := by
  obtain ⟨a, i, _, _, _, _, _, _, _, _⟩ := a
  obtain ⟨b, j, _, _, _, _, _, _, _, _⟩ := b
  simp only at ha hi
  subst ha
  have : i = j := funext fun S => funext fun T => funext fun h => hi S T h
  subst this
  rfl

end MayOb

namespace MayHom

variable {𝒜 𝒜' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜')

/-- A strict functor acts on May arrows. -/
def map {a b : MayOb 𝒜 n} (f : MayHom a b) : MayHom (a.map n F) (b.map n F) where
  α S := F.map (f.α S)
  src_α S := by rw [F.map_src, f.src_α]; rfl
  tgt_α S := by rw [F.map_tgt, f.tgt_α]; rfl
  α_empty := by rw [f.α_empty, F.map_ident, F.obj_unit]
  nat S T h := by
    have := congrArg F.map (f.nat S T h)
    rw [F.map_comp, F.map_comp, 𝒜'.comp_eq rfl (F.map_tensor _ _)] at this
    exact this

@[simp] lemma map_α {a b : MayOb 𝒜 n} (f : MayHom a b) (S : Finset (Fin n)) :
    (f.map n F).α S = F.map (f.α S) := rfl

end MayHom

namespace MayMor

variable {𝒜 𝒜' : StrictPermCat.{u}} (F : StrictPermFunctor 𝒜 𝒜')

/-- A strict functor acts on May arrows with their endpoints. -/
def map (f : MayMor 𝒜 n) : MayMor 𝒜' n := ⟨f.src.map n F, f.tgt.map n F, f.hom.map n F⟩

@[simp] lemma map_src (f : MayMor 𝒜 n) : (map n F f).src = f.src.map n F := rfl

@[simp] lemma map_tgt (f : MayMor 𝒜 n) : (map n F f).tgt = f.tgt.map n F := rfl

lemma ext' {x y : MayMor 𝒜 n} (h1 : x.src = y.src) (h2 : x.tgt = y.tgt) (h3 : x.hom.α = y.hom.α) : x = y := by
  obtain ⟨a, b, f⟩ := x
  obtain ⟨a', b', g⟩ := y
  simp only at h1 h2 h3
  subst h1 h2
  congr
  exact MayHom.ext h3

end MayMor

section mayCatProj

variable {𝒜 : StrictPermCat.{u}} {n : ℕ}

lemma mayCat_comp_eq {f f' g g' : MayMor 𝒜 n} (h : (mayCat 𝒜 n).tgt f = (mayCat 𝒜 n).src g)
    (h' : (mayCat 𝒜 n).tgt f' = (mayCat 𝒜 n).src g') (hf : f = f') (hg : g = g') :
    (mayCat 𝒜 n).comp f g h = (mayCat 𝒜 n).comp f' g' h' := by
  subst hf hg; rfl

@[simp] lemma mayCat_src (f : MayMor 𝒜 n) : (mayCat 𝒜 n).src f = f.src := rfl

@[simp] lemma mayCat_tgt (f : MayMor 𝒜 n) : (mayCat 𝒜 n).tgt f = f.tgt := rfl

@[simp] lemma mayCat_ident_src (a : MayOb 𝒜 n) : ((mayCat 𝒜 n).ident a).src = a := rfl

@[simp] lemma mayCat_ident_tgt (a : MayOb 𝒜 n) : ((mayCat 𝒜 n).ident a).tgt = a := rfl

@[simp] lemma mayCat_comp_src (f g : MayMor 𝒜 n) (h) : ((mayCat 𝒜 n).comp f g h).src = f.src := rfl

@[simp] lemma mayCat_comp_tgt (f g : MayMor 𝒜 n) (h) : ((mayCat 𝒜 n).comp f g h).tgt = g.tgt := rfl

end mayCatProj

end StableAdams.AlgebraicPermutativeCategories

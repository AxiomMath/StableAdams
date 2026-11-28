module

public import Mathlib.Tactic.Attr.Core
import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-!
# Strict symmetric monoidal (permutative) categories, presented by objects and arrows

A small category given by its sets of objects and arrows with
source, target, identities and composition, together with a strictly associative and strictly
unital tensor on objects and arrows and a symmetry satisfying naturality, the unit identities, the
involution and the hexagon. This is the presentation used by `PermCat`.
-/

universe u

namespace StableAdams.AlgebraicPermutativeCategories

/-- A category presented by objects, arrows, source, target, identity and composition. -/
structure ArrowCatP where
  Ob : Type u
  Mor : Type u
  src : Mor → Ob
  tgt : Mor → Ob
  ident : Ob → Mor
  comp : (f g : Mor) → tgt f = src g → Mor
  src_ident : ∀ a, src (ident a) = a
  tgt_ident : ∀ a, tgt (ident a) = a
  src_comp : ∀ f g h, src (comp f g h) = src f
  tgt_comp : ∀ f g h, tgt (comp f g h) = tgt g
  ident_comp : ∀ f, comp (ident (src f)) f (tgt_ident _) = f
  comp_ident : ∀ f, comp f (ident (tgt f)) (src_ident _).symm = f
  assoc : ∀ f g k (h₁ : tgt f = src g) (h₂ : tgt g = src k),
    comp (comp f g h₁) k ((tgt_comp f g h₁).trans h₂) =
      comp f (comp g k h₂) (h₁.trans (src_comp g k h₂).symm)

/-- A strict symmetric monoidal (permutative) category in the arrow presentation. -/
structure StrictPermCat extends ArrowCatP.{u} where
  unit : Ob
  tensorOb : Ob → Ob → Ob
  tensorMor : Mor → Mor → Mor
  src_tensor : ∀ f g, src (tensorMor f g) = tensorOb (src f) (src g)
  tgt_tensor : ∀ f g, tgt (tensorMor f g) = tensorOb (tgt f) (tgt g)
  tensor_ident : ∀ a b, tensorMor (ident a) (ident b) = ident (tensorOb a b)
  tensor_comp : ∀ f f' g g' (h : tgt f = src f') (h' : tgt g = src g'),
    tensorMor (comp f f' h) (comp g g' h') =
      comp (tensorMor f g) (tensorMor f' g') (by rw [tgt_tensor, src_tensor, h, h'])
  tensorOb_assoc : ∀ a b c, tensorOb (tensorOb a b) c = tensorOb a (tensorOb b c)
  tensorMor_assoc : ∀ f g k, tensorMor (tensorMor f g) k = tensorMor f (tensorMor g k)
  unit_tensorOb : ∀ a, tensorOb unit a = a
  tensorOb_unit : ∀ a, tensorOb a unit = a
  unit_tensorMor : ∀ f, tensorMor (ident unit) f = f
  tensorMor_unit : ∀ f, tensorMor f (ident unit) = f
  sym : Ob → Ob → Mor
  src_sym : ∀ a b, src (sym a b) = tensorOb a b
  tgt_sym : ∀ a b, tgt (sym a b) = tensorOb b a
  sym_natural : ∀ f g,
    comp (tensorMor f g) (sym (tgt f) (tgt g)) (by rw [tgt_tensor, src_sym]) =
      comp (sym (src f) (src g)) (tensorMor g f) (by rw [tgt_sym, src_tensor])
  sym_unit_left : ∀ a, sym unit a = ident a
  sym_unit_right : ∀ a, sym a unit = ident a
  sym_sym : ∀ a b, comp (sym a b) (sym b a) (by rw [tgt_sym, src_sym]) = ident (tensorOb a b)
  hexagon : ∀ a b c, sym (tensorOb a b) c =
    comp (tensorMor (ident a) (sym b c)) (tensorMor (sym a c) (ident b))
      (by rw [tgt_tensor, src_tensor, tgt_ident, tgt_sym, src_sym, src_ident, tensorOb_assoc])

end StableAdams.AlgebraicPermutativeCategories

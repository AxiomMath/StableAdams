module

public import StableAdams.CategoryTheory.Monoidal.Permutative.Continuous
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Topological permutative categories and their Γ-objects

This file works with continuous permutative categories (`ContPermCat`), which omit the two
well-pointedness axioms of a topological permutative category: that the unit object is a
nondegenerate basepoint and that the identity-arrow inclusion is a cofibration. Functors are
continuous on objects and arrows and strictly preserve all structure. A Γ-object of continuous
permutative categories is a functor from the skeleton of finite pointed sets
(`StableAdams.GammaSpaceHomotopyTheory.FinPt`) whose value at `0` is trivial.
-/

open CategoryTheory

namespace StableAdams.SectionedFibrationClassification

universe u

/-- A functor of continuous permutative categories: continuous on objects and arrows and
strictly compatible with all structure. -/
@[ext]
structure ContPermFunctor (P Q : ContPermCat.{u}) where
  obMap : P.Ob → Q.Ob
  morMap : P.Mor → Q.Mor
  continuous_obMap : Continuous obMap
  continuous_morMap : Continuous morMap
  src_morMap : ∀ f, Q.src (morMap f) = obMap (P.src f)
  tgt_morMap : ∀ f, Q.tgt (morMap f) = obMap (P.tgt f)
  morMap_ident : ∀ a, morMap (P.ident a) = Q.ident (obMap a)
  morMap_comp : ∀ f g h, morMap (P.comp f g h) =
    Q.comp (morMap f) (morMap g) (by rw [tgt_morMap, src_morMap, h])
  obMap_unit : obMap P.unit = Q.unit
  obMap_tensor : ∀ a b, obMap (P.tensorOb a b) = Q.tensorOb (obMap a) (obMap b)
  morMap_tensor : ∀ f g, morMap (P.tensorMor f g) = Q.tensorMor (morMap f) (morMap g)
  morMap_sym : ∀ a b, morMap (P.sym a b) = Q.sym (obMap a) (obMap b)

namespace ContPermFunctor

variable {P Q R : ContPermCat.{u}}

/-- The identity functor. -/
def id (P : ContPermCat.{u}) : ContPermFunctor P P where
  obMap := fun a => a
  morMap := fun f => f
  continuous_obMap := continuous_id
  continuous_morMap := continuous_id
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl
  obMap_unit := rfl
  obMap_tensor _ _ := rfl
  morMap_tensor _ _ := rfl
  morMap_sym _ _ := rfl

/-- Composition of functors. -/
def comp (F : ContPermFunctor P Q) (G : ContPermFunctor Q R) : ContPermFunctor P R where
  obMap := G.obMap ∘ F.obMap
  morMap := G.morMap ∘ F.morMap
  continuous_obMap := G.continuous_obMap.comp F.continuous_obMap
  continuous_morMap := G.continuous_morMap.comp F.continuous_morMap
  src_morMap f := by simp [G.src_morMap, F.src_morMap]
  tgt_morMap f := by simp [G.tgt_morMap, F.tgt_morMap]
  morMap_ident a := by simp [F.morMap_ident, G.morMap_ident]
  morMap_comp f g h := by simp only [Function.comp, F.morMap_comp, G.morMap_comp]
  obMap_unit := by simp [F.obMap_unit, G.obMap_unit]
  obMap_tensor a b := by simp [F.obMap_tensor, G.obMap_tensor]
  morMap_tensor f g := by simp [F.morMap_tensor, G.morMap_tensor]
  morMap_sym a b := by simp [F.morMap_sym, G.morMap_sym, Function.comp]

end ContPermFunctor

/-- The category of continuous permutative categories and strict continuous functors. -/
instance : Category ContPermCat.{u} where
  Hom := ContPermFunctor
  id := ContPermFunctor.id
  comp := ContPermFunctor.comp

/-- The trivial continuous permutative category: one object and one arrow. -/
def ContPermCat.IsTrivial (P : ContPermCat.{u}) : Prop := Subsingleton P.Ob ∧ Subsingleton P.Mor

/-! The skeleton of finite pointed sets `FinPt` (objects `n ↦ {0, …, n}`, pointed maps) is
`StableAdams.GammaSpaceHomotopyTheory.FinPt`, also available under this namespace. -/
export StableAdams.GammaSpaceHomotopyTheory (FinPt)

end StableAdams.SectionedFibrationClassification

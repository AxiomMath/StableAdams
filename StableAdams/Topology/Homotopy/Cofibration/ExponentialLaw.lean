module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead

/-!
# The exponential law in `TopCat`

For a locally compact space `X`, currying gives the adjunction `topBinProdRight' X ⊣ exp' X`
between `Y ↦ Y × X` and `Y ↦ C(X, Y)` (`topBinProdRightAdjExp'`), and `curriedArgSwap` swaps the
arguments of a curried map; it is an involution (`curriedArgSwap_curriedArgSwap`).
-/

universe u

open CategoryTheory _root_.CategoryTheory
open scoped Topology _root_.Topology

variable {X Y Y' Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z]

/-- `uncurry_curry` -/
lemma ContinuousMap.uncurry_curry [LocallyCompactSpace Y]
  (f : C(X × Y, Z)) : f = f.curry.uncurry := rfl

/-- `curry_uncurry` -/
lemma ContinuousMap.curry_uncurry [LocallyCompactSpace Y]
  (f : C(X, C(Y, Z))) : f = f.uncurry.curry := rfl

/-- An auxiliary lemma only used for showing the naturality of `topBinProdRightAdjExp'` -/
lemma TopCat.exp_homEquiv_naturality_right [LocallyCompactSpace X]
    (f : C(Y', Y)) (g : C(Y, C(X, Z))) :
  (g.comp f).uncurry = g.uncurry.comp (f.prodMap (ContinuousMap.id X)) := rfl

namespace TopCat
open _root_.TopCat

/-- The functor `Y ↦ Y × X` on `TopCat`, for a topological space `X`. -/
abbrev topBinProdRight' (X : Type u) [TopologicalSpace X] : TopCat ⥤ TopCat where
  obj Y := TopCat.of (Y × X)
  map {Y Z} f := ofHom (f.hom.prodMap (ContinuousMap.id X))

/-- The functor `Y ↦ C(X, Y)` on `TopCat`, for a topological space `X`. -/
abbrev exp' (X : Type u) [TopologicalSpace X] : TopCat ⥤ TopCat where
  obj Y := TopCat.of C(X, Y)
  map {Y Z} f := TopCat.ofHom ⟨fun g ↦ f.hom.comp g, f.hom.continuous_postcomp⟩

/-- The currying adjunction `topBinProdRight' X ⊣ exp' X`, for a locally compact space `X`. -/
noncomputable def topBinProdRightAdjExp'
    (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] :
    topBinProdRight' X ⊣ exp' X :=
  Adjunction.mkOfHomEquiv
  { homEquiv Y Z :=
    { toFun f := TopCat.ofHom f.hom.curry
      invFun f := TopCat.ofHom f.hom.uncurry
      left_inv _ := by simp only [hom_ofHom, ← ContinuousMap.uncurry_curry _, ofHom_hom]
      right_inv _ := by simp only [hom_ofHom, ← ContinuousMap.curry_uncurry _, ofHom_hom] }
    homEquiv_naturality_left_symm {Y' Y Z} f g := by
      simp only [Equiv.coe_fn_symm_mk, hom_comp, TopCat.exp_homEquiv_naturality_right, ofHom_comp]
    homEquiv_naturality_right {Y Z Z'} f g := by
      simp only [Equiv.coe_fn_mk, hom_comp]; rfl }

end TopCat

namespace ContinuousMap
open _root_.ContinuousMap

variable {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]

/-- `argSwap` -/
@[simp]
def argSwap : C(C(A × B, Y), C(B × A, Y)) where
  toFun f := f.comp ContinuousMap.prodSwap
  continuous_toFun := by fun_prop

/-- `curriedArgSwap` -/
def curriedArgSwap [LocallyCompactSpace A] [LocallyCompactSpace B] :
    C(C(A, C(B, Y)), C(B, C(A, Y))) where
  toFun f := ContinuousMap.curry <| argSwap <| ContinuousMap.uncurry f
  continuous_toFun := by
    refine Continuous.comp continuous_curry ?_
    exact Continuous.comp argSwap.continuous continuous_uncurry

lemma curriedArgSwap_curriedArgSwap [LocallyCompactSpace A] [LocallyCompactSpace B] :
  curriedArgSwap ∘ (curriedArgSwap (A := A) (B := B) (Y := Y)) = id := rfl

end ContinuousMap

---------------------------------------------------------------

end StableAdams.GammaSpaceHomotopyTheory.Whitehead

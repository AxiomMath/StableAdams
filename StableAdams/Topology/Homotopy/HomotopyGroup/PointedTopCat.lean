module

public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Aesop.BuiltinRules
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init

@[expose] public section

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead.CategoryTheory
end StableAdams.GammaSpaceHomotopyTheory.Whitehead.CategoryTheory

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of
https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead


/-!
# Pointed topological spaces and induced maps of homotopy groups
-/

universe u


open CategoryTheory _root_.CategoryTheory
open scoped Topology _root_.Topology Topology.Homotopy _root_.Topology.Homotopy


variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


/-- `PointedTopCat` -/
abbrev PointedTopCat := Under (TopCat.of PUnit)

namespace PointedTopCat


/-- Make a pointed topological space from `X` and a piont in `X`. -/
abbrev of (point : X) : PointedTopCat.{u} :=
  Under.mk <| TopCat.ofHom <| ContinuousMap.const _ point

/-- Typecheck a `ContinuousMap` as a morphism in `PointedTopCat`, by choosing a point in `X`. -/
abbrev ofHom (f : C(X, Y)) (point : X) :
    PointedTopCat.of point ⟶ PointedTopCat.of (f point) :=
  Under.homMk (TopCat.ofHom f)

/-- Regard a pointed topological space as simply a topological space. -/
abbrev as (X : PointedTopCat.{u}) : TopCat.{u} := X.right

/-- The distinguished piont of a pointed topological space -/
abbrev point (X : PointedTopCat.{u}) : X.as := (TopCat.Hom.hom X.hom) PUnit.unit

/-- A morphism between pointed topological spaces maps the base point to the base point. -/
lemma w {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : f.right X.point = Y.point := by
  change (TopCat.Hom.hom (X.hom ≫ f.right)) _ = _
  rw [Under.w]

end PointedTopCat


namespace Pointed
open _root_.Pointed

lemma isIso_iff_bijective {A B : Type u} {a₀ : A} {b₀ : B}
    (f : Pointed.of a₀ ⟶ Pointed.of b₀) : IsIso f ↔ Function.Bijective f := by
  constructor
  · intro isof
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ ha
      have h1 : (f ≫ inv f) a₁ = (f ≫ inv f) a₂ := by
        change (inv f) (f a₁) = (inv f) (f a₂)
        rw [ha]
      simp_all
    · intro b
      refine ⟨(inv f) b, ?_⟩
      simp_all
  · intro bf
    constructor
    obtain ⟨g, ⟨gl, gr⟩⟩ := Function.bijective_iff_has_inverse.mp bf
    use { toFun := g,
          map_point := by
            dsimp only
            have : f a₀ = b₀ := f.map_point
            rw [← this, gl a₀] }
    constructor
    · ext a; exact gl a
    · ext b; exact gr b

end Pointed


namespace GenLoop
open _root_.GenLoop

/-- The map of `GenLoop`s induced by a morphism `f : X ⟶ Y` of pointed topological spaces -/
def inducedMap' (n : ℕ) {X Y : PointedTopCat} (f : X ⟶ Y) :
    Ω^ (Fin n) X.as X.point → Ω^ (Fin n) Y.as Y.point :=
  fun α ↦ ⟨f.right.hom.comp α.val, fun i hi ↦ by
    rw [ContinuousMap.comp_apply, ← PointedTopCat.w f]
    congr 1
    exact α.property i hi ⟩

/-- The map of `GenLoop`s induced by a continuous map `f : C(X, Y)` -/
abbrev inducedMap (n : ℕ) (x : X) (f : C(X, Y)) :
    Ω^ (Fin n) X x → Ω^ (Fin n) Y (f x) :=
  inducedMap' n (PointedTopCat.ofHom f x)

end GenLoop


namespace HomotopyGroup
open _root_.HomotopyGroup









namespace inducedPointedHom

/-- `isoTarget` -/
noncomputable abbrev isoTarget (n : ℕ) {f g : C(X, Y)} (x₀ : X) (gf : g = f) :
    Pointed.of (default : π_ n Y (g x₀)) ≅ Pointed.of (default : π_ n Y (f x₀)) :=
  gf ▸ Iso.refl _

end inducedPointedHom

namespace inducedPointedHom'

/-- `isoTarget` -/
noncomputable abbrev isoTarget
    (n : ℕ) {X Y : TopCat.{u}} (x₀ : X) {f g : X ⟶ Y} (gf : g = f) :
    Pointed.of (default : π_ n Y (g x₀)) ≅ Pointed.of (default : π_ n Y (f x₀)) :=
  gf ▸ Iso.refl _

end inducedPointedHom'

end HomotopyGroup

end StableAdams.GammaSpaceHomotopyTheory.Whitehead

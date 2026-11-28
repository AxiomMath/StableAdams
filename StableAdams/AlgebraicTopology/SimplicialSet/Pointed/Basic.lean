/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Category.Pointed

import Mathlib.Tactic.Lemma

@[expose] public section

/- Adapted from `TauCeti/AlgebraicTopology/SimplicialSet/Pointed/Basic.lean` in https://github.com/TauCetiProject/TauCeti at revision
da4d8dc48847cea93910477b85cf0cd427f169b3 (Apache 2.0, the Tau Ceti contributors). -/

/-!
# Pointed simplicial sets

A pointed simplicial set is an object of the native undercategory of the standard
zero-simplex. Evaluating its pointing gives a point in every degree, preserved by
all simplicial operators. Conversely, the points of a simplicial object in
`Pointed` define a map from the zero-simplex. These constructions give an explicit
equivalence, allowing based simplicial constructions to use either presentation.
-/

universe u

open CategoryTheory CategoryTheory.ConcreteCategory Simplicial

namespace StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- Simplicial sets with a chosen point, using the native undercategory. -/
abbrev PointedSSet := Under (Δ[0] : SSet.{u})

namespace PointedSSet

/-- The chosen simplex in each degree of a pointed simplicial set. -/
def point (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) : X.right.obj n :=
  X.hom.app n (SSet.stdSimplex.const 0 0 n)

@[simp]
lemma point_mk {X : SSet.{u}} (p : Δ[0] ⟶ X) (n : SimplexCategoryᵒᵖ) :
    point (Under.mk p) n = p.app n (SSet.stdSimplex.const 0 0 n) := (rfl)

@[simp]
lemma hom_app (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) (x : Δ[0].obj n) :
    X.hom.app n x = X.point n := by
  congr 1
  exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

@[simp]
lemma map_point (X : PointedSSet.{u}) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    X.right.map f (X.point n) = X.point m := by
  simpa only [types_comp_apply, hom_app] using (congr_hom (X.hom.naturality f)
    (SSet.stdSimplex.const 0 0 n)).symm

@[simp]
lemma app_point {X Y : PointedSSet.{u}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    f.right.app n (X.point n) = Y.point n := by
  simpa only [NatTrans.comp_app, types_comp_apply, hom_app] using
    congr_hom (congr_app (Under.w f) n) (SSet.stdSimplex.const 0 0 n)

/-- A composite of based maps acts on simplices as the composite of the two functions. This is not
a `simp` lemma, since `simp` unfolds the composite through `Under.comp_right` and
`NatTrans.comp_app`; it gives that unfolding in one rewrite. -/
lemma comp_right_app_apply {X Y Z : PointedSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    (f ≫ g).right.app n x = g.right.app n (f.right.app n x) := (rfl)

/-- Evaluate a pointed simplicial set as a simplicial object in pointed types. -/
def toSimplicialPointed : PointedSSet.{u} ⥤ SimplicialObject Pointed.{u} where
  obj X :=
    { obj n := Pointed.of (X.point n)
      map f := ⟨X.right.map f, X.map_point f⟩
      map_id n := Pointed.Hom.ext (by funext x; exact congr_hom (X.right.map_id n) x)
      map_comp f g := Pointed.Hom.ext (by
        funext x
        exact congr_hom (X.right.map_comp f g) x) }
  map f :=
    { app n := ⟨f.right.app n, app_point f n⟩
      naturality n m g := Pointed.Hom.ext (by
        funext x
        exact congr_hom (f.right.naturality g) x) }

/-- Recover a pointed simplicial set from its compatible degreewise points. -/
def fromSimplicialPointed : SimplicialObject Pointed.{u} ⥤ PointedSSet.{u} where
  -- Fix the underlying functor to the native forgetful image.
  obj X := Under.mk (show Δ[0] ⟶ X ⋙ forget Pointed from
    { app n := ↾(fun _ ↦ (X.obj n).point)
      naturality n m f := by
        ext x
        exact ((X.map f).map_point).symm })
  map f := Under.homMk (CategoryTheory.Functor.whiskerRight f (forget Pointed)) (by
    ext n x
    exact (f.app n).map_point)

@[simp]
lemma toSimplicialPointed_obj_obj (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSimplicialPointed.obj X).obj n = Pointed.of (X.point n) := (rfl)

@[simp]
lemma fromSimplicialPointed_obj_right (X : SimplicialObject Pointed.{u}) :
    (fromSimplicialPointed.obj X).right = X ⋙ forget Pointed := (rfl)

/-- The conversion back to a pointed simplicial set preserves every simplex. -/
def unitIso : 𝟭 PointedSSet.{u} ≅ toSimplicialPointed ⋙ fromSimplicialPointed :=
  NatIso.ofComponents (fun X ↦ Under.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _))
    (by ext n x; exact X.hom_app n x)) (by intros; ext n x; rfl)

/-- The degreewise pointed presentation is recovered by the identity maps. -/
def counitIso : fromSimplicialPointed ⋙ toSimplicialPointed ≅
    𝟭 (SimplicialObject Pointed.{u}) :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun n ↦ Pointed.Iso.mk (Equiv.refl _) rfl)) (by intros; ext n x; rfl)

lemma unitIso_hom_app_right_app (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (unitIso.hom.app X).right.app n = eqToHom (by simp) := (rfl)

lemma unitIso_inv_app_right_app (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (unitIso.inv.app X).right.app n = eqToHom (by simp) := (rfl)

lemma counitIso_hom_app_app (X : SimplicialObject Pointed.{u}) (n : SimplexCategoryᵒᵖ) :
    (forget Pointed).map (counitIso.hom.app X |>.app n) = eqToHom (by
      simp only [Functor.comp_obj, Functor.id_obj, toSimplicialPointed_obj_obj]
      exact congrArg (fun Y : SSet ↦ Y.obj n) (fromSimplicialPointed_obj_right X)) := (rfl)

lemma counitIso_inv_app_app (X : SimplicialObject Pointed.{u}) (n : SimplexCategoryᵒᵖ) :
    (forget Pointed).map (counitIso.inv.app X |>.app n) = eqToHom (by
      simp only [Functor.comp_obj, Functor.id_obj, toSimplicialPointed_obj_obj]
      exact (congrArg (fun Y : SSet ↦ Y.obj n) (fromSimplicialPointed_obj_right X)).symm) := (rfl)

/-- The equivalence between native pointed simplicial sets and simplicial pointed types. -/
def simplicialPointedEquivalence : PointedSSet.{u} ≌ SimplicialObject Pointed.{u} where
  functor := toSimplicialPointed
  inverse := fromSimplicialPointed
  unitIso := unitIso
  counitIso := counitIso
  functor_unitIso_comp X := by ext n x; rfl

@[simp]
lemma simplicialPointedEquivalence_functor :
    simplicialPointedEquivalence.{u}.functor = toSimplicialPointed := (rfl)

@[simp]
lemma simplicialPointedEquivalence_inverse :
    simplicialPointedEquivalence.{u}.inverse = fromSimplicialPointed := (rfl)

end PointedSSet

end StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

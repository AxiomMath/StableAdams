module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Tau Ceti's pointed mapping object and the displayed `M(A, K)`

Adapted from Tau Ceti, revision `da4d8dc` (namespace `StableAdams.GammaSpaceHomotopyTheory.Models.Tau`):
* `TauCeti/AlgebraicTopology/SimplicialSet/Pointed/Basic.lean`: `PointedSSet := Under Δ[0]`,
  `PointedSSet.point`, `PointedSSet.fromSimplicialPointed`;
* `TauCeti/AlgebraicTopology/SimplicialSet/Pointed/Closed.lean`: `PointedSSet.basedMaps` (the
  pointed mapping object `Map_*(X, Y)`, the subcomplex of based maps of Mathlib's internal hom).

For pointed simplicial
sets `A, K` (simplicial objects in `Pointed`), the displayed `M(A, K)` (`PtSSet.mapObj`) identifies
with Tau Ceti's `Map_*(A, K)` by evaluation of its natural family
(`mapObjIso`, `mapObjIso_hom_app_coe_app`), compatibly with all simplicial operators
(it is a natural isomorphism of simplicial sets).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.Tau

/-- Adapted from `TauCeti.PointedSSet`: simplicial sets with a chosen point (the undercategory). -/
abbrev PointedSSet := Under (Δ[0] : SSet.{u})

namespace PointedSSet

/-- Adapted from `TauCeti.PointedSSet.point`. -/
def point (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) : X.right.obj n :=
  X.hom.app n (SSet.stdSimplex.const 0 0 n)

/-- Adapted from `TauCeti.PointedSSet.fromSimplicialPointed`. -/
def fromSimplicialPointed : SimplicialObject Pointed.{u} ⥤ PointedSSet.{u} where
  obj X := Under.mk (show Δ[0] ⟶ X ⋙ forget Pointed from
    { app n := ↾(fun _ ↦ (X.obj n).point)
      naturality n m f := by
        ext x
        exact ((X.map f).map_point).symm })
  map f := Under.homMk (CategoryTheory.Functor.whiskerRight f (forget Pointed)) (by
    ext n x
    exact (f.app n).map_point)

variable (X Y : PointedSSet.{u})

/-- Adapted from `TauCeti.PointedSSet.basedMaps`. -/
def basedMaps : SSet.Subcomplex ((ihom X.right).obj Y.right) where
  obj n := {φ | ∀ m (f : n ⟶ m), φ.app m f (X.point m) = Y.point m}
  map g _ hφ m f := hφ m (g ≫ f)

end PointedSSet

/-! ### The identification `M(A, K) ≅ Map_*(A, K)` -/

open PtSSet PointedSSet

variable (A K : PtSSet.{u})

/-- Evaluation of the natural family: `M(A, K)_n ≃ Map_*(A, K)_n`. -/
def mapObjEquiv (n : SimplexCategoryᵒᵖ) :
    MapFam A K n.unop ≃ (basedMaps (fromSimplicialPointed.obj A)
      (fromSimplicialPointed.obj K)).obj n where
  toFun Φ := ⟨{ app := fun m f => ↾(Φ.app m f.unop).toFun
                naturality := fun {m m'} g f => by
                  ext a
                  exact Φ.nat g f.unop a },
    fun m f => (Φ.app m f.unop).map_point⟩
  invFun φ :=
    { app := fun k α => ⟨fun a => φ.1.app k α.op a, φ.2 k α.op⟩
      nat := fun {k l} θ α a =>
        ConcreteCategory.congr_hom (φ.1.naturality θ α.op) a }
  left_inv Φ := rfl
  right_inv φ := rfl

/-- **`M(A, K) ≅ Map_*(A, K)`** as simplicial sets (compatible with all simplicial operators). -/
def mapObjIso : PtSSet.toSSet.obj (mapObj A K) ≅
    (basedMaps (fromSimplicialPointed.obj A) (fromSimplicialPointed.obj K)).toSSet :=
  NatIso.ofComponents (fun n => (mapObjEquiv A K n).toIso) (fun _ => rfl)

/-- The identification is evaluation of the natural family. -/
lemma mapObjIso_hom_app_coe_app {n m : SimplexCategoryᵒᵖ} (Φ : MapFam A K n.unop) (f : n ⟶ m)
    (a : A.obj m) :
    (((mapObjIso A K).hom.app n Φ).1.app m f) a = (Φ.app m f.unop).toFun a := rfl

end StableAdams.GammaSpaceHomotopyTheory.Models.Tau

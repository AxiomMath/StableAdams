module

public import StableAdams.Topology.Category.CGWH.Pointed.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Pointed CGWH spaces are closed: the internal hom is `Map_*`

* `isWeakHausdorff_mapStar`: for weak Hausdorff `Z`, `Map_*(A, Z) = k{f ∈ Hom_C(A, Z) | f a₀ = z₀}`
  (`StableAdams.ArithmeticFractureSquare.CompactTest.MapStar`) is weak Hausdorff (its diagonal is the intersection of the
  pullbacks of the closed diagonal of `Z ×ₖ Z` along the evaluations).
* `mapStar A Z`: the object `Map_*(A, Z)` based at the constant map.
* `curryEquiv`: `(A ∧ Y ⟶ Z) ≃ (Y ⟶ Map_*(A, Z))`, built from `pointedFamilyEquiv`.
* `MonoidalClosed PtCGWH` with `ihom A = Map_*(A, -)`.
-/

open CategoryTheory MonoidalCategory Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SectionedFibrationClassification.PtCGWH

/-! ### `Map_*(A, Z)` is weak Hausdorff -/

section MapStarWH

variable {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z]

/-- Evaluation `Map_*(A, Z) → Z` at `a`. -/
def evalAt (a₀ : A) (z₀ : Z) (a : A) : C(MapStar.{u} a₀ z₀, Z) :=
  ⟨fun m => (WithGeneratedByTopology.equiv m).1 a, by
    let f : C(tests.{u} (CompHaus.of PUnit.{u + 1}), A) := ContinuousMap.const _ a
    have h1 := ContinuousMapGeneratedBy.continuous_precomp (T := Z) f
    have h2 : Continuous fun g : C(tests.{u} (CompHaus.of PUnit.{u + 1}), Z) => g PUnit.unit :=
      continuous_eval_const _
    exact h2.comp (h1.comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv))⟩

theorem mapStar_ext {a₀ : A} {z₀ : Z} {m m' : MapStar.{u} a₀ z₀}
    (h : ∀ a, (WithGeneratedByTopology.equiv m).1 a = (WithGeneratedByTopology.equiv m').1 a) :
    m = m' :=
  WithGeneratedByTopology.equiv.injective (Subtype.ext (DFunLike.ext _ _ h))

theorem isWeakHausdorff_mapStar (hZ : IsWeakHausdorff Z) (a₀ : A) (z₀ : Z) :
    IsWeakHausdorff (MapStar.{u} a₀ z₀) := by
  apply isWeakHausdorff_of_isClosed_diag
  have : diag (MapStar.{u} a₀ z₀) =
      ⋂ a, (kProdMap.{u} (evalAt a₀ z₀ a) (evalAt a₀ z₀ a)) ⁻¹' diag Z := by
    ext p
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h a => congrArg (evalAt a₀ z₀ a) h, fun h => mapStar_ext h⟩
  rw [this]
  exact isClosed_iInter fun a => (isClosed_diag_kProd hZ).preimage (kProdMap _ _).continuous

end MapStarWH

/-! ### The internal hom object -/

/-- The constant map, the basepoint of `Map_*(A, Z)`. -/
def constMap {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z] (a₀ : A) (z₀ : Z) :
    MapStar.{u} a₀ z₀ :=
  WithGeneratedByTopology.equiv.symm
    ⟨⟨fun _ => z₀, (continuous_const (y := z₀)).continuousGeneratedBy⟩, rfl⟩

/-- `Map_*(A, Z)`, based at the constant map. -/
def mapStar (A Z : PtCGWH.{u}) : PtCGWH.{u} :=
  of (MapStar.{u} A.pt Z.pt) (isWeakHausdorff_mapStar Z.wh A.pt Z.pt) (constMap A.pt Z.pt)

theorem mapStar_carrier (A Z : PtCGWH.{u}) :
    ((mapStar A Z : PtCGWH.{u}) : Type u) = MapStar.{u} A.pt Z.pt := rfl

/-- Evaluation of an element of `Map_*(A, Z)`. -/
def ev {A Z : PtCGWH.{u}} (m : mapStar A Z) (a : A) : Z :=
  (WithGeneratedByTopology.equiv (show MapStar.{u} A.pt Z.pt from m)).1 a

theorem mapStar_hom_ext {A Z : PtCGWH.{u}} {m m' : mapStar A Z} (h : ∀ a, ev m a = ev m' a) :
    m = m' :=
  mapStar_ext h

theorem ev_pt {A Z : PtCGWH.{u}} (a : A) : ev (mapStar A Z).pt a = Z.pt := rfl

/-! ### The exponential law -/

variable {A Y Z : PtCGWH.{u}}

/-- The pointed family `A ×ₖ Y → Z` of a map out of `A ∧ Y`. -/
def toFamily (f : smash A Y ⟶ Z) : PointedFamily.{u} (T := Y) A.pt Z.pt :=
  ⟨(Hom.toFun f).comp (smashMk A Y), fun t => (congrArg f (mk_pt_left t)).trans (map_pt' f)⟩

/-- Adjoint `Y → Map_*(A, Z)` of `f : A ∧ Y → Z`. -/
def curry (f : smash A Y ⟶ Z) : Y ⟶ mapStar A Z :=
  homMk (pointedFamilyEquiv A.pt Z.pt (toFamily f))
    (mapStar_hom_ext fun a => (congrArg f (mk_pt_right a)).trans (map_pt' f))

@[simp] theorem ev_curry (f : smash A Y ⟶ Z) (y : Y) (a : A) : ev (curry f y) a = f (sm a y) := rfl

/-- Adjoint `A ∧ Y → Z` of `g : Y → Map_*(A, Z)`. -/
def uncurry (g : Y ⟶ mapStar A Z) : smash A Y ⟶ Z :=
  desc ((pointedFamilyEquiv A.pt Z.pt).symm (Hom.toFun g)).1 (by
    rintro a y (rfl | rfl)
    · exact ((pointedFamilyEquiv A.pt Z.pt).symm (Hom.toFun g)).2 y
    · exact congrArg (fun m => ev m a) (map_pt' g))

@[simp] theorem uncurry_sm (g : Y ⟶ mapStar A Z) (a : A) (y : Y) :
    uncurry g (sm a y) = ev (g y) a := rfl

/-- **The exponential law** `(A ∧ Y ⟶ Z) ≃ (Y ⟶ Map_*(A, Z))`. -/
def curryEquiv (A Y Z : PtCGWH.{u}) : (smash A Y ⟶ Z) ≃ (Y ⟶ mapStar A Z) where
  toFun := curry
  invFun := uncurry
  left_inv _ := hom_ext2 fun _ _ => rfl
  right_inv _ := hom_ext fun _ => mapStar_hom_ext fun _ => rfl

theorem curryEquiv_naturality {Y' : PtCGWH.{u}} (f : Y' ⟶ Y) (g : smash A Y ⟶ Z) :
    curryEquiv A Y' Z ((tensorLeft A).map f ≫ g) = f ≫ curryEquiv A Y Z g :=
  hom_ext fun _ => mapStar_hom_ext fun _ => rfl

/-- The internal hom functor `Map_*(A, -)`. -/
def ihom' (A : PtCGWH.{u}) : PtCGWH.{u} ⥤ PtCGWH.{u} :=
  Adjunction.rightAdjointOfEquiv (F := tensorLeft A) (G_obj := mapStar A)
    (fun Y Z => curryEquiv A Y Z) fun _ _ _ f g => curryEquiv_naturality f g

/-- `A ∧ - ⊣ Map_*(A, -)`. -/
def smashMapStarAdjunction (A : PtCGWH.{u}) : tensorLeft A ⊣ ihom' A :=
  Adjunction.adjunctionOfEquivRight _ _

instance : MonoidalClosed PtCGWH.{u} where
  closed A := ⟨ihom' A, smashMapStarAdjunction A⟩

theorem ihom_obj_eq (A Z : PtCGWH.{u}) : (ihom A).obj Z = mapStar A Z := rfl

theorem monoidalClosed_curry_eq (f : A ⊗ Y ⟶ Z) : MonoidalClosed.curry f = curry f := rfl

/-- Postcomposition is the action of `ihom A` on morphisms. -/
theorem ihom_map_ev {Z' : PtCGWH.{u}} (h : Z ⟶ Z') (m : mapStar A Z) (a : A) :
    ev ((ihom A).map h m) a = h (ev m a) := rfl

end StableAdams.SectionedFibrationClassification.PtCGWH

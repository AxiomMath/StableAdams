module

public import StableAdams.CategoryTheory.Monoidal.DayConvolution.Braided
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

/-!
# The Day convolution unit at a pair of levels

For Day functors `F G : C ⊛⥤ V`, `ηd F G x y : F x ⊗ G y ⟶ (F ⊗ G) (x ⊗ y)` is the component of
the Day convolution unit `DayFunctor.η F G` at `(x, y)`. It is compatible with the whiskerings
(`ηd_whiskerLeft`, `ηd_whiskerRight`) and with the associator (`ηd_assoc_hom`) of `C ⊛⥤ V`, and
it is natural in `x` (`map_whiskerRight_ηd`).

For `C` and `V` symmetric monoidal and a monoid `S` in `C ⊛⥤ V`, `ρF S Y : (S ⊗ Y) ⊗ S ⟶ S ⊗ Y` is
the right action of `S` on the free module `S ⊗ Y`: the braiding `(S ⊗ Y) ⊗ S ≅ S ⊗ (S ⊗ Y)`
followed by the multiplication of `S`.
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped MonoidalCategory.ExternalProduct DayFunctor

set_option linter.unusedSectionVars false

namespace StableAdams.SectionedFibrationClassification.SymSp.MixedGen

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {V : Type u₂} [Category.{v₂} V]
    [MonoidalCategory C] [MonoidalCategory V]
    [∀ (F G : C ⥤ V), (tensor C).HasPointwiseLeftKanExtension (F ⊠ G)]
    [(Functor.fromPUnit.{0} <| 𝟙_ C).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ V)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (tensor C) d) (tensorRight v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorLeft v)]
    [∀ (v : V) (d : C), Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 C).prod <| Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
    [∀ (v : V) (d : C × C), Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor C).prod (𝟭 C)) d) (tensorRight v)]

section Day

/-- The Day unit with its codomain written as a level of the Day product. -/
noncomputable def ηd (F G : C ⊛⥤ V) (x y : C) :
    F.functor.obj x ⊗ G.functor.obj y ⟶ (F ⊗ G).functor.obj (x ⊗ y) :=
  (DayFunctor.η F G).app (x, y)

lemma ηd_eq (F G : C ⊛⥤ V) (x y : C) : ηd F G x y = (DayFunctor.η F G).app (x, y) := rfl

@[reassoc]
lemma ηd_whiskerLeft (F : C ⊛⥤ V) {G G' : C ⊛⥤ V} (g : G ⟶ G') (x y : C) :
    ηd F G x y ≫ (F ◁ g).natTrans.app (x ⊗ y) =
      F.functor.obj x ◁ g.natTrans.app y ≫ ηd F G' x y :=
  DayFunctor.η_app_comp_whiskerLeft_natTrans_app F g x y

@[reassoc]
lemma ηd_whiskerRight {F F' : C ⊛⥤ V} (f : F ⟶ F') (G : C ⊛⥤ V) (x y : C) :
    ηd F G x y ≫ (f ▷ G).natTrans.app (x ⊗ y) =
      f.natTrans.app x ▷ G.functor.obj y ≫ ηd F' G x y :=
  DayFunctor.η_app_comp_whiskerRight_natTrans_app f G x y

@[reassoc]
lemma ηd_assoc_hom (F G H : C ⊛⥤ V) (x y z : C) :
    ηd F G x y ▷ H.functor.obj z ≫ ηd (F ⊗ G) H (x ⊗ y) z ≫
        (α_ F G H).hom.natTrans.app ((x ⊗ y) ⊗ z) =
      (α_ _ _ _).hom ≫ F.functor.obj x ◁ ηd G H y z ≫ ηd F (G ⊗ H) x (y ⊗ z) ≫
        (F ⊗ G ⊗ H).functor.map (α_ x y z).inv :=
  DayFunctor.η_app_whiskerRight_comp_η_app_comp_associator_hom_natTrans_app F G H x y z

/-- Naturality of the Day unit in the first variable. -/
@[reassoc]
lemma map_whiskerRight_ηd (F G : C ⊛⥤ V) {x x' : C} (f : x ⟶ x') (y : C) :
    F.functor.map f ▷ G.functor.obj y ≫ ηd F G x' y =
      ηd F G x y ≫ (F ⊗ G).functor.map (f ▷ y) := by
  have h := (DayFunctor.η F G).naturality (X := (x, y)) (Y := (x', y)) (f, 𝟙 y)
  simp only [externalProductBifunctor_obj_obj, Functor.comp_obj, tensor_obj,
    externalProductBifunctor_obj_map, Functor.comp_map, tensor_map] at h
  simpa [ηd] using h

end Day

section Comm

variable [SymmetricCategory C] [SymmetricCategory V]

/-- The right action `M ⊗ S ⟶ M` of the free module `M = S ⊙ Y`, with clean types. -/
noncomputable abbrev ρF (S Y : C ⊛⥤ V) [MonObj S] : (S ⊗ Y) ⊗ S ⟶ S ⊗ Y :=
  (β_ (S ⊗ Y) S).hom ≫ (α_ S S Y).inv ≫ (MonObj.mul : S ⊗ S ⟶ S) ▷ Y

end Comm

end StableAdams.SectionedFibrationClassification.SymSp.MixedGen

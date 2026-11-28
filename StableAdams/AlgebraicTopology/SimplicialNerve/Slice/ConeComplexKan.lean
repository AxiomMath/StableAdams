module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplex
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Maps into `G_d(A)` are cone families

A map `φ : Y → G_d(A)` is a cone family over `Y` (`toFam`, `isCone_toFam`): its value at `(y, u)` is
the value of the family `φ(y)` at `(id, u)`, and the family of `φ(y)` is the cone family of `φ`
pulled back along `y` (`app_eq_toFam`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve ProductCone

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O}

/-! ### Maps into `G_d(A)` are cone families -/

/-- **The cone family of a map** `φ : Y → G_d(A)`. -/
noncomputable def toFam {A : O} {Y : SSet.{v}} (φ : Y ⟶ G K d A) : Fam K d A Y := fun t B h =>
  { app := fun U => ↾fun yc => ((φ.app U yc.1).1 t B h).app U
      ((idS U, yc.2) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj U)
    naturality := fun U V θ => by
      refine ConcreteCategory.hom_ext _ _ fun yc => ?_
      obtain ⟨y, c⟩ := yc
      change ((φ.app V (Y.map θ y)).1 t B h).app V
          ((idS V, (Cb.{v} B).map θ c) : (stdSimplex.obj V.unop ⊗ Cb.{v} B : SSet.{v}).obj V) =
        (EnrichedCategory.Hom (V := SSet.{v}) A (ob K d t h.vert)).map θ
          (((φ.app U y).1 t B h).app U ((idS U, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj U))
      rw [NatTrans.naturality_apply φ θ y]
      change ((φ.app U y).1 t B h).app V
          (((stdSimplex.map θ.unop).app V (idS V), (Cb.{v} B).map θ c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj V) = _
      rw [map_idS]
      exact NatTrans.naturality_apply ((φ.app U y).1 t B h) θ
        ((idS U, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj U) }

lemma toFam_app {A : O} {Y : SSet.{v}} (φ : Y ⟶ G K d A) (t B h) {U : SimplexCategoryᵒᵖ} (y : Y.obj U)
    (c : (Cb.{v} B).obj U) :
    (toFam φ t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
      ((φ.app U y).1 t B h).app U ((idS U, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj U) := rfl

lemma isCone_toFam {A : O} {Y : SSet.{v}} (φ : Y ⟶ G K d A) : IsCone (toFam φ) :=
  ⟨fun t B h w hw U y c hc => (φ.app U y).2.1 t B h w hw U (idS U) c hc,
   fun t B h w hw U y c hc => (φ.app U y).2.2 t B h w hw U (idS U) c hc⟩

/-- **The family of `φ(y)` is the cone family of `φ` pulled back along `y`.** -/
lemma app_eq_toFam {A : O} {Y : SSet.{v}} (φ : Y ⟶ G K d A) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) (t B h)
    {V : SimplexCategoryᵒᵖ} (s : (stdSimplex.obj U.unop : SSet.{v}).obj V) (c : (Cb.{v} B).obj V) :
    ((φ.app U y).1 t B h).app V ((s, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj V) =
      (toFam φ t B h).app V ((Y.map (stdSimplex.objEquiv s).op y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj V) := by
  rw [toFam_app, NatTrans.naturality_apply φ (stdSimplex.objEquiv s).op y]
  change _ = ((φ.app U y).1 t B h).app V
    (((stdSimplex.map (stdSimplex.objEquiv s)).app V (idS V), c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj V)
  rw [map_objEquiv_idS]

end SufCone

end StableAdams.SectionedFibrationClassification

module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.LowDimensionalSimplices
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.CoherentNerve
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Building edges and triangles of `Cat_∞`

Faces of the edge `edgePt p` are the vertices of its objects; the edge of an identity point is the
degenerate edge; and a triangle `triPt` with prescribed edges `p, q, r` from an edge `L` of `𝒞(E, G)`
joining `r` to the composite of `p` and `q`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.SectionedFibrationClassification

namespace QCatEnr

universe u

open SSet CubeNerve Binerve

lemma eId_eqToHom {X Y : QCatObj.{u}} (h : X = Y) :
    eId SSet.{u} X ≫ eqToHom (congrArg₂ (fun A B => EnrichedCategory.Hom (V := SSet.{u}) A B) h h) = eId SSet.{u} Y := by
  subst h
  simp

lemma T0_eq (a : T.{u} 0) : a = tt 0 := tt_eq (Subsingleton.elim _ _)

/-- **Vertices of `Cat_∞` are determined by their object.** -/
lemma vtx_ext {v w : Smp.{u} 0} (h : v.obj (tt 0) = w.obj (tt 0)) : v = w := by
  have hobj : ∀ a, v.obj a = w.obj a := fun a => by rw [T0_eq a]; exact h
  refine ext_data hobj fun a b hab => ?_
  obtain rfl := T0_eq a
  obtain rfl := T0_eq b
  rw [(toData _ _ v).f_id, (toData _ _ w).f_id, Category.assoc]
  exact congrArg (toUnit _ ≫ ·) (eId_eqToHom (hobj (tt 0)))

lemma edgePt_δ₁ {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) : CatInf.{u}.δ 1 (edgePt p) = vtx E :=
  vtx_ext rfl

lemma edgePt_δ₀ {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) : CatInf.{u}.δ 0 (edgePt p) = vtx F :=
  vtx_ext rfl

/-- **The edge of `Cat_∞` of a point** `p : 𝟙 ⟶ 𝒞(E, F)`, as an edge between the object vertices. -/
noncomputable def edgeOfPt {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) :
    CatInf.{u}.Edge (vtx E) (vtx F) :=
  SSet.Edge.mk (edgePt p) (edgePt_δ₁ p) (edgePt_δ₀ p)

/-- **The edge of `Cat_∞` of an ordinary arrow** `f : E ⟶ F`. -/
noncomputable def edgeOf {E F : QCatObj.{u}} (f : E ⟶ F) : CatInf.{u}.Edge (vtx E) (vtx F) :=
  edgeOfPt (eHomEquiv SSet.{u} f)

end QCatEnr

end StableAdams.SectionedFibrationClassification

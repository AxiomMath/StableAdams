module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
public import Mathlib

@[expose] public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open private intervalEnd productInterval_end from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor

variable {K : SSet.{u}} (f : K ⟶ K)

private def bothEnds (K : SSet.{u}) : K ⨿ K ⟶ K ⊗ interval :=
  coprod.desc (intervalEnd K 0) (intervalEnd K 1)

private def attachEnds : K ⨿ K ⟶ K := coprod.desc (𝟙 K) f

/-- The unpointed simplicial interval with its two ends attached by the identity and f. -/
def simplicialEndPushout : SSet.{u} := pushout (bothEnds K) (attachEnds f)

def simplicialTorusVertex : K ⟶ simplicialEndPushout f := pushout.inr _ _

def simplicialTorusCylinder : K ⊗ interval ⟶ simplicialEndPushout f := pushout.inl _ _

/-- The ordinary product prism in the realization of the simplicial interval product. -/
def simplicialTorusPrismHomeo (K : SSet.{u}) :
    unitInterval × SSet.toTop.obj K ≃ₜ SSet.toTop.obj (K ⊗ interval) :=
  (Homeomorph.prodComm _ _).trans
    (((Homeomorph.refl _).prodCongr intervalHomeo).trans (productHomeoOfCompact K interval).symm)

private theorem prism_endpoint (i : Fin 2) (x : SSet.toTop.obj K) :
    simplicialTorusPrismHomeo K ((if i = 0 then 0 else 1), x) =
      SSet.toTop.map (intervalEnd K i) x :=
  productInterval_end K i x

private theorem endpoint_zero :
    intervalEnd K 0 ≫ simplicialTorusCylinder f = simplicialTorusVertex f := by
  have h := congrArg (coprod.inl ≫ ·) (pushout.condition
    (f := bothEnds K) (g := attachEnds f))
  simpa only [bothEnds, attachEnds, ← Category.assoc, coprod.inl_desc, Category.id_comp,
    simplicialTorusCylinder, simplicialTorusVertex] using h

private theorem endpoint_one :
    intervalEnd K 1 ≫ simplicialTorusCylinder f = f ≫ simplicialTorusVertex f := by
  have h := congrArg (coprod.inr ≫ ·) (pushout.condition
    (f := bothEnds K) (g := attachEnds f))
  simpa only [bothEnds, attachEnds, ← Category.assoc, coprod.inr_desc,
    simplicialTorusCylinder, simplicialTorusVertex] using h

private def realVertex :=
  (SSet.toTop.map (simplicialTorusVertex f)).hom

private def realCylinder :=
  (SSet.toTop.map (simplicialTorusCylinder f)).hom.comp ⟨simplicialTorusPrismHomeo K, (simplicialTorusPrismHomeo K).continuous⟩

private def toReal :
    C(Torus (realizedEnd f), SSet.toTop.obj (simplicialEndPushout f)) :=
  desc (realizedEnd f) (realVertex f) (realCylinder f) (fun x => by
    change SSet.toTop.map (simplicialTorusCylinder f) (simplicialTorusPrismHomeo K (0, x)) =
      SSet.toTop.map (simplicialTorusVertex f) x
    rw [show simplicialTorusPrismHomeo K (0, x) = _ from prism_endpoint (K := K) 0 x,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, endpoint_zero])
    (fun x => by
      change SSet.toTop.map (simplicialTorusCylinder f) (simplicialTorusPrismHomeo K (1, x)) =
        SSet.toTop.map (simplicialTorusVertex f) (SSet.toTop.map f x)
      rw [show simplicialTorusPrismHomeo K (1, x) = _ from prism_endpoint (K := K) 1 x,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, endpoint_one,
        Functor.map_comp, ConcreteCategory.comp_apply])

private theorem realizationSquare :
    IsPushout (SSet.toTop.map (bothEnds K)) (SSet.toTop.map (attachEnds f))
      (SSet.toTop.map (simplicialTorusCylinder f)) (SSet.toTop.map (simplicialTorusVertex f)) :=
  (IsPushout.of_hasPushout (bothEnds K) (attachEnds f)).map SSet.toTop

private abbrev cylinderBack :=
  TopCat.ofHom ((cylinder (realizedEnd f)).comp ⟨(simplicialTorusPrismHomeo K).symm, (simplicialTorusPrismHomeo K).symm.continuous⟩)

private abbrev vertexBack := TopCat.ofHom (vertex (realizedEnd f))

private theorem realize_ends :
    SSet.toTop.map (bothEnds K) ≫ cylinderBack f =
      SSet.toTop.map (attachEnds f) ≫ vertexBack f := by
  apply (isColimitOfPreserves SSet.toTop (coprodIsCoprod K K)).hom_ext
  intro j
  rcases j with ⟨j⟩
  cases j
  · change SSet.toTop.map coprod.inl ≫ (SSet.toTop.map (bothEnds K) ≫ cylinderBack f) =
      SSet.toTop.map coprod.inl ≫ (SSet.toTop.map (attachEnds f) ≫ vertexBack f)
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp only [bothEnds, attachEnds, coprod.inl_desc, CategoryTheory.Functor.map_id, Category.id_comp]
    ext x
    change cylinder (realizedEnd f) ((simplicialTorusPrismHomeo K).symm (SSet.toTop.map (intervalEnd K 0) x)) =
      vertex (realizedEnd f) x
    rw [← prism_endpoint (K := K) 0 x, Homeomorph.symm_apply_apply]
    exact cylinder_zero _ x
  · change SSet.toTop.map coprod.inr ≫ (SSet.toTop.map (bothEnds K) ≫ cylinderBack f) =
      SSet.toTop.map coprod.inr ≫ (SSet.toTop.map (attachEnds f) ≫ vertexBack f)
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp only [bothEnds, attachEnds, coprod.inr_desc]
    ext x
    change cylinder (realizedEnd f) ((simplicialTorusPrismHomeo K).symm (SSet.toTop.map (intervalEnd K 1) x)) =
      vertex (realizedEnd f) (SSet.toTop.map f x)
    rw [← prism_endpoint (K := K) 1 x, Homeomorph.symm_apply_apply]
    exact cylinder_one _ x

private def fromReal :
    C(SSet.toTop.obj (simplicialEndPushout f), Torus (realizedEnd f)) :=
  ((realizationSquare f).desc (cylinderBack f) (vertexBack f) (realize_ends f)).hom

private theorem fromReal_vertex (x : SSet.toTop.obj K) :
    fromReal f (realVertex f x) = vertex (realizedEnd f) x :=
  ConcreteCategory.congr_hom ((realizationSquare f).inr_desc _ _ _) x

private theorem fromReal_cylinder (w : unitInterval × SSet.toTop.obj K) :
    fromReal f (realCylinder f w) = cylinder (realizedEnd f) w := by
  have e := ConcreteCategory.congr_hom ((realizationSquare f).inl_desc
    (cylinderBack f) (vertexBack f) (realize_ends f)) (simplicialTorusPrismHomeo K w)
  change fromReal f (realCylinder f w) =
    cylinder (realizedEnd f) ((simplicialTorusPrismHomeo K).symm (simplicialTorusPrismHomeo K w)) at e
  rwa [Homeomorph.symm_apply_apply] at e

/-- Realization of the literal two-endpoint pushout is the ordinary closed mapping torus. -/
def realizedEndTorusHomeo : Torus (realizedEnd f) ≃ₜ SSet.toTop.obj (simplicialEndPushout f) where
  toFun := toReal f
  invFun := fromReal f
  continuous_toFun := (toReal f).continuous
  continuous_invFun := (fromReal f).continuous
  left_inv z := by
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl x => exact fromReal_vertex f x
      | inr w => exact fromReal_cylinder f w
  right_inv z := by
    have e : TopCat.ofHom ((toReal f).comp (fromReal f)) = 𝟙 (SSet.toTop.obj (simplicialEndPushout f)) := by
      apply (realizationSquare f).hom_ext
      · ext x
        change toReal f (fromReal f (SSet.toTop.map (simplicialTorusCylinder f) x)) =
          SSet.toTop.map (simplicialTorusCylinder f) x
        obtain ⟨w, rfl⟩ := (simplicialTorusPrismHomeo K).surjective x
        change toReal f (fromReal f (realCylinder f w)) = _
        rw [fromReal_cylinder]
        rfl
      · ext x
        change toReal f (fromReal f (realVertex f x)) = realVertex f x
        rw [fromReal_vertex]
        rfl
    exact ConcreteCategory.congr_hom e z

theorem realizedEndTorusHomeo_vertex (x : SSet.toTop.obj K) :
    realizedEndTorusHomeo f (vertex (realizedEnd f) x) =
      SSet.toTop.map (simplicialTorusVertex f) x := rfl

theorem realizedEndTorusHomeo_cylinder (w : unitInterval × SSet.toTop.obj K) :
    realizedEndTorusHomeo f (cylinder (realizedEnd f) w) =
      SSet.toTop.map (simplicialTorusCylinder f) (simplicialTorusPrismHomeo K w) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

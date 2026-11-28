module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateReindex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

def transportTypeFunctor {C : Type*} [Category C] (F : C ⥤ Type u)
    (G : C → Type u) (e : ∀ X, F.obj X ≃ G X) : C ⥤ Type u where
  obj := G
  map {X Y} f := ↾fun c ↦ e Y (F.map f ((e X).symm c))
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro c
    exact (congrArg (e X) (ConcreteCategory.congr_hom (F.map_id X)
      ((e X).symm c))).trans ((e X).apply_symm_apply c)
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro c
    have h₁ := congrArg (e Z)
      (ConcreteCategory.congr_hom (F.map_comp f g) ((e X).symm c))
    have h₂ := congrArg (fun a : F.obj Y ↦ e Z (F.map g a))
      ((e Y).symm_apply_apply (F.map f ((e X).symm c)))
    exact h₁.trans h₂.symm

def coordinateGammaOb (P : FixedSmashData.{u}) : GrPt ⥤ Type u :=
  transportTypeFunctor (gammaOb P) (fun X ↦ ObSp P X.I)
    (fun X ↦ (obHomeomorph P X.I).toEquiv)

def coordinateGammaMor (P : FixedSmashData.{u}) : GrPt ⥤ Type u :=
  transportTypeFunctor (gammaMor P) (fun X ↦ MorSp P X.I)
    (fun X ↦ (morHomeomorph P X.I).toEquiv)

theorem coordinateGammaOb_actual (P : FixedSmashData.{u}) {X Y : GrPt}
    (d : X ⟶ Y) (c : ObSp P X.I) :
    (coordinateGammaOb P).map d c = coordinateObject P X.I Y.I d.1 d.2.2 c := rfl

theorem coordinateGammaMor_actual (P : FixedSmashData.{u}) {X Y : GrPt}
    (d : X ⟶ Y) (c : MorSp P X.I) :
    (coordinateGammaMor P).map d c = (reindexCoordinates P X.I Y.I d.1 d.2.2).morMap c :=
  rfl

theorem coordinateGammaOb_id (P : FixedSmashData.{u}) (X : GrPt) (c : ObSp P X.I) :
    (coordinateGammaOb P).map (𝟙 X) c = c :=
  ConcreteCategory.congr_hom ((coordinateGammaOb P).map_id X) c

theorem coordinateGammaOb_comp (P : FixedSmashData.{u}) {X Y Z : GrPt}
    (d : X ⟶ Y) (e : Y ⟶ Z) (c : ObSp P X.I) :
    (coordinateGammaOb P).map (d ≫ e) c =
      (coordinateGammaOb P).map e ((coordinateGammaOb P).map d c) :=
  ConcreteCategory.congr_hom ((coordinateGammaOb P).map_comp d e) c

theorem coordinateGammaMor_id (P : FixedSmashData.{u}) (X : GrPt) (c : MorSp P X.I) :
    (coordinateGammaMor P).map (𝟙 X) c = c :=
  ConcreteCategory.congr_hom ((coordinateGammaMor P).map_id X) c

theorem coordinateGammaMor_comp (P : FixedSmashData.{u}) {X Y Z : GrPt}
    (d : X ⟶ Y) (e : Y ⟶ Z) (c : MorSp P X.I) :
    (coordinateGammaMor P).map (d ≫ e) c =
      (coordinateGammaMor P).map e ((coordinateGammaMor P).map d c) :=
  ConcreteCategory.congr_hom ((coordinateGammaMor P).map_comp d e) c

end StableAdams.PrincipalizationUnitCorrection

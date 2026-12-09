module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.HigherUnitReindex
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.PrincipalizationUnitCorrection
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.MaySectionCocycle

variable (P : FixedSmashData.{u})

def pointA {X Y : GrPt} (d : X ⟶ Y)
    (v : ∀ t : {t : Fin (X.n + 1) // t ≠ 0}, P.V (X.I t))
    (h : HigherUnits P 0 X.I) : ∀ s : {s : Fin (Y.n + 1) // s ≠ 0}, P.V (Y.I s) :=
  (coordinateObject P X.I Y.I d.1 d.2.2 (v, h)).1

theorem coordinateObject_split {X Y : GrPt} (d : X ⟶ Y)
    (v : ∀ t : {t : Fin (X.n + 1) // t ≠ 0}, P.V (X.I t))
    (h : HigherUnits P 0 X.I) :
    coordinateObject P X.I Y.I d.1 d.2.2 (v, h) =
      (pointA P d v h, higherReindex P X.I Y.I d.1 d.2.2 h) :=
  Prod.ext rfl (higherReindex_actual P X.I Y.I d.1 d.2.2 (v, h))

theorem pointA_id (X : GrPt)
    (v : ∀ t : {t : Fin (X.n + 1) // t ≠ 0}, P.V (X.I t))
    (h : HigherUnits P 0 X.I) : pointA P (𝟙 X) v h = v :=
  congrArg (fun z : ObSp P X.I ↦ (show ObCoordT P X.I from z).1)
    (coordinateGammaOb_id P X (show ObSp P X.I from (v, h)))

theorem pointA_comp {X Y Z : GrPt} (d : X ⟶ Y) (e : Y ⟶ Z)
    (v : ∀ t : {t : Fin (X.n + 1) // t ≠ 0}, P.V (X.I t))
    (h : HigherUnits P 0 X.I) :
    pointA P (d ≫ e) v h =
      pointA P e (pointA P d v h) (higherReindex P X.I Y.I d.1 d.2.2 h) := by
  have he := congrArg (fun z : ObSp P Z.I ↦ (show ObCoordT P Z.I from z).1)
    (coordinateGammaOb_comp P d e (show ObSp P X.I from (v, h)))
  simp only [coordinateGammaOb_actual] at he
  rw [coordinateObject_split P d v h] at he
  exact he

theorem pointA_action {X Y : GrPt} (d : X ⟶ Y)
    (v : ∀ t : {t : Fin (X.n + 1) // t ≠ 0}, P.V (X.I t))
    (h : HigherUnits P 0 X.I) (l : LabCoordT P X.I) :
    pointA P d (actV v l.1) (fun T ↦ h T * l.2 T) =
      actV (pointA P d v h) (labelReindex P X.I Y.I d.1 d.2.2 h l).1 := by
  have he := congrArg Prod.fst (coordinate_endpoint P X.I Y.I d.1 d.2.2 (v, h) l)
  rw [labelReindex_actual] at he
  exact he

end StableAdams.MaySectionCocycle

module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateReindex
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.StoredUnit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable (P : FixedSmashData.{u}) {A B : Type} [DecidableEq A] [LinearOrder A]
  [Fintype A] [DecidableEq B] [LinearOrder B] {a₀ : A} {b₀ : B}
  (I : NatGrade A a₀) (J : NatGrade B b₀) (d : A → B)
  (e : NatGrade.push d b₀ I = J)

def zeroCoordinates (h : HigherUnits P a₀ I) : ObCoordT P I :=
  (fun t ↦ P.pt (I t), h)

def higherReindex (h : HigherUnits P a₀ I) : HigherUnits P b₀ J :=
  (coordinateObject P I J d e (zeroCoordinates P I h)).2

def labelReindex (h : HigherUnits P a₀ I) (l : LabCoordT P I) : LabCoordT P J :=
  coordinateLabel P I J d e (zeroCoordinates P I h) l

theorem higherReindex_actual (c : ObCoordT P I) :
    (coordinateObject P I J d e c).2 = higherReindex P I J d e c.2 :=
  coordinate_higher_independent P I J d e rfl

theorem labelReindex_actual (c : ObCoordT P I) (l : LabCoordT P I) :
    coordinateLabel P I J d e c l = labelReindex P I J d e c.2 l :=
  coordinate_label_independent P I J d e (c := c) (c' := zeroCoordinates P I c.2) rfl l

end StableAdams.PrincipalizationUnitCorrection

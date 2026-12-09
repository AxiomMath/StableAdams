module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
import Mathlib.Algebra.Order.Algebra

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable (P : FixedSmashData.{u}) {A B : Type} [DecidableEq A] [LinearOrder A]
  [Fintype A] [DecidableEq B] [LinearOrder B] {a₀ : A} {b₀ : B}
  (I : NatGrade A a₀) (J : NatGrade B b₀) (d : A → B)
  (e : NatGrade.push d b₀ I = J)

def reindexCoordinates : KArrowFunctor (coordK P I) (coordK P J) :=
  ((coordInvFunctor P I).comp (reindexEnrK d b₀ e)).comp (coordFunctor P J)

def coordinateObject (c : ObCoordT P I) : ObCoordT P J :=
  (reindexCoordinates P I J d e).obMap (show ObSp P I from c)

def coordinateLabel (c : ObCoordT P I) (l : LabCoordT P I) : LabCoordT P J :=
  (show ObCoordT P J × LabCoordT P J from
    (reindexCoordinates P I J d e).morMap (show MorSp P I from (c, l))).2

theorem coordinateObject_actual (c : ObCoordT P I) :
    coordinateObject P I J d e c =
      toSp ((reindexEnrK d b₀ e).obMap (fromSp (show ObSp P I from c))) := rfl

theorem coordinateLabel_actual (c : ObCoordT P I) (l : LabCoordT P I) :
    coordinateLabel P I J d e c l =
      (show ObCoordT P J × LabCoordT P J from
        toMorSp ((reindexEnrK d b₀ e).morMap
          (fromMorSp (show MorSp P I from (c, l))))).2 := rfl

theorem coordinate_source (c : ObCoordT P I) (l : LabCoordT P I) :
    (show ObCoordT P J × LabCoordT P J from
      (reindexCoordinates P I J d e).morMap (show MorSp P I from (c, l))).1 =
        coordinateObject P I J d e c :=
  (reindexCoordinates P I J d e).src_morMap _

theorem coordinate_endpoint (c : ObCoordT P I) (l : LabCoordT P I) :
    coordinateObject P I J d e (actSp c l) =
      actSp (coordinateObject P I J d e c) (coordinateLabel P I J d e c l) := by
  have h := (reindexCoordinates P I J d e).tgt_morMap
    (show MorSp P I from (c, l))
  change actSp _ _ = coordinateObject P I J d e (actSp c l) at h
  rw [coordinate_source] at h
  exact h.symm

theorem coordinate_one (c : ObCoordT P I) :
    coordinateLabel P I J d e c (fun _ ↦ 1, fun _ ↦ 1) =
      (fun _ ↦ 1, fun _ ↦ 1) :=
  congrArg (fun z : MorSp P J ↦ (show ObCoordT P J × LabCoordT P J from z).2)
    ((reindexCoordinates P I J d e).morMap_ident (show ObSp P I from c))

theorem coordinate_cocycle (c : ObCoordT P I) (l k : LabCoordT P I) :
    coordinateLabel P I J d e c
        (fun t ↦ l.1 t * k.1 t, fun T ↦ l.2 T * k.2 T) =
      (fun t ↦ (coordinateLabel P I J d e c l).1 t *
          (coordinateLabel P I J d e (actSp c l) k).1 t,
        fun T ↦ (coordinateLabel P I J d e c l).2 T *
          (coordinateLabel P I J d e (actSp c l) k).2 T) :=
  congrArg (fun z : MorSp P J ↦ (show ObCoordT P J × LabCoordT P J from z).2)
    ((reindexCoordinates P I J d e).morMap_comp
      (show MorSp P I from (c, l)) (show MorSp P I from (actSp c l, k)) rfl)

theorem coordinate_higher_independent {c c' : ObCoordT P I} (h : c.2 = c'.2) :
    (coordinateObject P I J d e c).2 = (coordinateObject P I J d e c').2 := by
  apply hcoord_reindex_indep d e
  have h₁ := congrArg (fun z : ObSp P I ↦ (show ObCoordT P I from z).2)
    (toSp_fromSp (P := P) (show ObSp P I from c))
  have h₂ := congrArg (fun z : ObSp P I ↦ (show ObCoordT P I from z).2)
    (toSp_fromSp (P := P) (show ObSp P I from c'))
  exact h₁.trans (h.trans h₂.symm)

theorem coordinate_label_independent {c c' : ObCoordT P I}
    (h : c.2 = c'.2) (l : LabCoordT P I) :
    coordinateLabel P I J d e c l = coordinateLabel P I J d e c' l := by
  apply outCoord_reindex_indep d e
  · have h₁ := congrArg (fun z : MorSp P I ↦
      (show ObCoordT P I × LabCoordT P I from z).1.2)
      (toMorSp_fromMorSp (P := P) (show MorSp P I from (c, l)))
    have h₂ := congrArg (fun z : MorSp P I ↦
      (show ObCoordT P I × LabCoordT P I from z).1.2)
      (toMorSp_fromMorSp (P := P) (show MorSp P I from (c', l)))
    exact h₁.trans (h.trans h₂.symm)
  · have h₁ := congrArg (fun z : MorSp P I ↦
      (show ObCoordT P I × LabCoordT P I from z).2)
      (toMorSp_fromMorSp (P := P) (show MorSp P I from (c, l)))
    have h₂ := congrArg (fun z : MorSp P I ↦
      (show ObCoordT P I × LabCoordT P I from z).2)
      (toMorSp_fromMorSp (P := P) (show MorSp P I from (c', l)))
    exact h₁.trans h₂.symm

end StableAdams.PrincipalizationUnitCorrection

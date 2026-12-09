module

public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SuspensionTimePush
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.SuspensionTime
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A strong neighborhood deformation of a suspension fat wedge

The time push from the preceding module descends through both suspension
quotients. On the open set where either upper-pole radius is less than one
half, its endpoint lands in the literal fat wedge. The homotopy fixes the
entire fat wedge at every time.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR

open StableAdams.SphereKTheory.HopfSuspensionHemisphere

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The distance in time from the upper suspension pole. -/
def radius (z : Suspension X) : unitInterval :=
  flip (suspensionTime z)

@[simp] theorem radius_mk (t : unitInterval) (x : X) :
    radius (Suspension.mk t x) = flip t := rfl

theorem continuous_radius : Continuous (radius (X := X)) :=
  continuous_flip.comp continuous_suspensionTime

/-- The chosen upper pole of an inhabited suspension. -/
def upperPole (X : Type*) [TopologicalSpace X] [Nonempty X] : Suspension X :=
  Suspension.mk 1 (Classical.choice ‹Nonempty X›)

@[simp] theorem radius_upperPole [Nonempty X] :
    radius (upperPole X) = 0 := by
  simp [upperPole]

private theorem timeDeform_respects (s v : unitInterval)
    (a b : unitInterval × X) (h : Suspension.Rel X a b) :
    Suspension.mk (pushTime s a.1 v) a.2 =
      Suspension.mk (pushTime s b.1 v) b.2 := by
  apply Quot.sound
  refine ⟨congrArg (fun t : unitInterval => pushTime s t v) h.1, ?_⟩
  rcases h.2 with hz | ho | hxy
  · exact Or.inl (by rw [hz, pushTime_endpoint_zero])
  · exact Or.inr (Or.inl (by rw [ho, pushTime_endpoint_one]))
  · exact Or.inr (Or.inr hxy)

/-- Time deformation of one suspension factor, parametrized by the radius
of the other factor. -/
def timeDeform (p : (unitInterval × unitInterval) × Suspension X) :
    Suspension X :=
  Suspension.lift
    (fun a : unitInterval × X => Suspension.mk (pushTime p.1.1 a.1 p.1.2) a.2)
    (timeDeform_respects p.1.1 p.1.2) p.2

@[simp] theorem timeDeform_mk (s v t : unitInterval) (x : X) :
    timeDeform ((s, v), Suspension.mk t x) =
      Suspension.mk (pushTime s t v) x := rfl

/-- Joint continuity descends through the suspension quotient. -/
theorem continuous_timeDeform :
    Continuous (timeDeform (X := X)) := by
  have hq : Topology.IsQuotientMap
      (fun a : unitInterval × X => Suspension.mk a.1 a.2) :=
    isQuotientMap_quot_mk
  apply hq.continuous_lift_prod_right
  change Continuous (fun p : (unitInterval × unitInterval) ×
      (unitInterval × X) =>
    Suspension.mk (pushTime p.1.1 p.2.1 p.1.2) p.2.2)
  have ht : Continuous (fun p : (unitInterval × unitInterval) ×
      (unitInterval × X) => pushTime p.1.1 p.2.1 p.1.2) :=
    continuous_pushTime.comp
      ((continuous_fst.fst.prodMk continuous_fst.snd).prodMk
        continuous_snd.fst)
  exact Suspension.continuous_mk.comp (ht.prodMk continuous_snd.snd)

@[simp] theorem timeDeform_upperPole [Nonempty X] (s v : unitInterval) :
    timeDeform ((s, v), upperPole X) = upperPole X := by
  simp [upperPole]

@[simp] theorem timeDeform_other_zero (s : unitInterval) (z : Suspension X) :
    timeDeform ((s, 0), z) = z := by
  obtain ⟨t, x, rfl⟩ := Suspension.exists_rep z
  simp

/-- At time one, a sufficiently small smaller radius is sent to the upper
pole of its suspension. -/
theorem timeDeform_one_eq_upperPole [Nonempty X] (v : unitInterval)
    (z : Suspension X) (hsmall : (radius z : ℝ) ≤ 1 / 2)
    (hle : (radius z : ℝ) ≤ (v : ℝ)) :
    timeDeform ((1, v), z) = upperPole X := by
  obtain ⟨t, x, rfl⟩ := Suspension.exists_rep z
  change Suspension.mk (pushTime 1 t v) x = upperPole X
  have ht : pushTime 1 t v = 1 :=
    pushTime_one_of_radius_small t v (by simpa using hle) (by simpa using hsmall)
  rw [ht]
  exact Suspension.mk_one x (Classical.choice ‹Nonempty X›)

variable [Nonempty X] [Nonempty Y]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR

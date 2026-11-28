module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfFaceHomeomorph
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The time coordinate of the Hopf suspension map

Both the topological join and suspension quotient relations preserve the
interval parameter. The Hopf construction also preserves this parameter.
These facts connect the literal product-disk faces to the two suspension
hemispheres in the base of its mapping cone.
-/

noncomputable section

namespace StableAdams.SphereKTheory.HopfSuspensionHemisphere

/-- The continuous time coordinate on an arbitrary suspension. -/
def suspensionTime {X : Type*} [TopologicalSpace X] :
    Suspension X → unitInterval :=
  Suspension.lift (fun a : unitInterval × X => a.1)
    (by intro a b h; exact h.1)

@[simp] theorem suspensionTime_mk {X : Type*} [TopologicalSpace X]
    (t : unitInterval) (x : X) :
    suspensionTime (Suspension.mk t x) = t := rfl

/-- The suspension time coordinate is continuous. -/
theorem continuous_suspensionTime {X : Type*} [TopologicalSpace X] :
    Continuous (suspensionTime (X := X)) := by
  exact Suspension.continuous_lift
    (fun a : unitInterval × X => a.1)
    (by intro a b h; exact h.1) continuous_fst

/-- The quotient Hopf construction preserves interval time exactly. -/
theorem suspensionTime_toSuspension {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (μ : C(X × Y, Z)) (z : TopologicalJoin X Y) :
    suspensionTime (TopologicalJoin.toSuspension μ z) =
      StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime z := by
  rcases TopologicalJoin.exists_rep z with ⟨x, t, y, rfl⟩
  rfl

end StableAdams.SphereKTheory.HopfSuspensionHemisphere

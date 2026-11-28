module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.Comparison

@[expose] public section

set_option backward.privateInPublic true

/-!
# Height formulas for the two Puppe deformations

The first stage raises the outer cone height to the maximum of the inner
and outer heights. The second stage shrinks the inner height after this
normalization, leaving the outer maximum height fixed.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

/-- Interpolate between two unit-interval heights. -/
def blendTime (a b s : unitInterval) : unitInterval :=
  Set.Icc.convexComb a b s

@[simp] theorem blendTime_zero (a b : unitInterval) :
    blendTime a b 0 = a := Set.Icc.convexComb_zero _ _

@[simp] theorem blendTime_one (a b : unitInterval) :
    blendTime a b 1 = b := Set.Icc.convexComb_one _ _

@[simp] theorem blendTime_self (a s : unitInterval) :
    blendTime a a s = a := Set.Icc.convexComb_eq _ _

/-- At deformation time `s`, raise outer height `v` toward `max(v,u)`.
The inner height `u` is not changed in this stage. -/
def raiseTime (s u v : unitInterval) : unitInterval :=
  blendTime v (maxTime v u) s

/-- Outer height assigned to a point of the bottom suspension. -/
def bottomRaiseTime (s u : unitInterval) : unitInterval :=
  blendTime 0 u s

theorem continuous_raiseTime :
    Continuous (fun p : unitInterval × (unitInterval × unitInterval) =>
      raiseTime p.1 p.2.1 p.2.2) := by
  unfold raiseTime blendTime maxTime
  fun_prop

theorem continuous_bottomRaiseTime :
    Continuous (fun p : unitInterval × unitInterval =>
      bottomRaiseTime p.1 p.2) := by
  unfold bottomRaiseTime blendTime
  fun_prop

@[simp] theorem raiseTime_zero (u v : unitInterval) :
    raiseTime 0 u v = v := by
  simp [raiseTime]

@[simp] theorem raiseTime_one (u v : unitInterval) :
    raiseTime 1 u v = maxTime v u := by
  simp [raiseTime]

@[simp] theorem raiseTime_inner_zero (s v : unitInterval) :
    raiseTime s 0 v = v := by
  simp [raiseTime]

@[simp] theorem raiseTime_outer_one (s u : unitInterval) :
    raiseTime s u 1 = 1 := by
  simp [raiseTime]

@[simp] theorem raiseTime_outer_zero (s u : unitInterval) :
    raiseTime s u 0 = bottomRaiseTime s u := by
  simp [raiseTime, bottomRaiseTime]

@[simp] theorem bottomRaiseTime_zero (u : unitInterval) :
    bottomRaiseTime 0 u = 0 := by simp [bottomRaiseTime]

@[simp] theorem bottomRaiseTime_one (u : unitInterval) :
    bottomRaiseTime 1 u = u := by simp [bottomRaiseTime]

@[simp] theorem bottomRaiseTime_inner_zero (s : unitInterval) :
    bottomRaiseTime s 0 = 0 := by simp [bottomRaiseTime]

/-- Shrink the inner height to zero after outer-height normalization. -/
def shrinkTime (s u : unitInterval) : unitInterval :=
  blendTime u 0 s

theorem continuous_shrinkTime :
    Continuous (fun p : unitInterval × unitInterval => shrinkTime p.1 p.2) := by
  unfold shrinkTime blendTime
  fun_prop

@[simp] theorem shrinkTime_zero (u : unitInterval) :
    shrinkTime 0 u = u := by simp [shrinkTime]

@[simp] theorem shrinkTime_one (u : unitInterval) :
    shrinkTime 1 u = 0 := by simp [shrinkTime]

@[simp] theorem shrinkTime_inner_zero (s : unitInterval) :
    shrinkTime s 0 = 0 := by simp [shrinkTime]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

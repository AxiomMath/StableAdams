module

public import StableAdams.Topology.Circle.PeriodQuotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Scalar winding on the complex unit circle

A continuous circle self-map has a lift along the exponential covering of
one closed period. Its two endpoint lifts differ by an integer multiple of
`2 * pi`. This is the integer later used to represent the determinant of
an equatorial finite-unitary transition.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

/-- The pullback of a circle self-map along one exponential traversal. -/
def circlePath (f : C(Circle, Circle)) : C(unitInterval, Circle) :=
  ⟨fun t => f (Circle.exp (2 * Real.pi * (t : ℝ))),
    f.continuous.comp (Circle.exp.continuous.comp (by fun_prop))⟩

private theorem circlePath_zero (f : C(Circle, Circle)) :
    circlePath f 0 = Circle.exp ((f 1 : Circle).val.arg) := by
  simp [circlePath, Circle.exp_arg]

/-- Lift the exponential traversal of a circle map to a real path. -/
def lift (f : C(Circle, Circle)) : C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath (circlePath f)
    ((f 1 : Circle).val.arg) (circlePath_zero f)

/-- The real path projects to the given circle map. -/
theorem exp_lift (f : C(Circle, Circle)) (t : unitInterval) :
    Circle.exp (lift f t) = f (Circle.exp (2 * Real.pi * (t : ℝ))) := by
  have h := congrFun
    (Circle.isCoveringMap_exp.liftPath_lifts (circlePath f)
      ((f 1 : Circle).val.arg) (circlePath_zero f)) t
  exact h

/-- The lifted endpoints differ by an integer number of periods. -/
theorem exists_lift_endpoint_integer (f : C(Circle, Circle)) :
    ∃ k : ℤ, lift f 1 = lift f 0 + (k : ℝ) * (2 * Real.pi) := by
  apply Circle.exp_eq_exp.mp
  calc
    Circle.exp (lift f 1) = f (Circle.exp (2 * Real.pi * (1 : ℝ))) := exp_lift f 1
    _ = f (Circle.exp (2 * Real.pi * (0 : ℝ))) := by simp
    _ = Circle.exp (lift f 0) := (exp_lift f 0).symm

/-- The scalar winding integer supplied by the exponential covering. -/
def winding (f : C(Circle, Circle)) : ℤ :=
  Classical.choose (exists_lift_endpoint_integer f)

/-- The winding integer measures the endpoint difference of the lift. -/
theorem lift_endpoint (f : C(Circle, Circle)) :
    lift f 1 = lift f 0 + (winding f : ℝ) * (2 * Real.pi) :=
  Classical.choose_spec (exists_lift_endpoint_integer f)

/-- Normalize the full-period real coordinate to the unit interval. -/
def periodUnitParam : C(PeriodInterval, unitInterval) where
  toFun t := ⟨t.1 / (2 * Real.pi),
    unitInterval.div_mem t.property.1 (by positivity) t.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div_const _

@[simp] theorem periodUnitParam_start : periodUnitParam periodStart = 0 := by
  apply Subtype.ext
  simp [periodUnitParam, periodStart]

@[simp] theorem periodUnitParam_end : periodUnitParam periodEnd = 1 := by
  apply Subtype.ext
  have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp [periodUnitParam, periodEnd, hne]

/-- The real lift expressed on the closed full-period interval. -/
def periodLift (f : C(Circle, Circle)) : C(PeriodInterval, ℝ) :=
  (lift f).comp periodUnitParam

@[simp] theorem periodLift_start (f : C(Circle, Circle)) :
    periodLift f periodStart = lift f 0 := by
  change lift f (periodUnitParam periodStart) = lift f 0
  rw [periodUnitParam_start]

@[simp] theorem periodLift_end (f : C(Circle, Circle)) :
    periodLift f periodEnd = lift f 1 := by
  change lift f (periodUnitParam periodEnd) = lift f 1
  rw [periodUnitParam_end]

/-- The period lift projects to the original map on the quotient circle. -/
theorem exp_periodLift (f : C(Circle, Circle)) (t : PeriodInterval) :
    Circle.exp (periodLift f t) = f (fullPeriodExp t) := by
  have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (periodUnitParam t : ℝ) = (t : ℝ) := by
    change 2 * Real.pi * (t.1 / (2 * Real.pi)) = t.1
    field_simp [hne]
  calc
    Circle.exp (periodLift f t) =
        f (Circle.exp (2 * Real.pi * (periodUnitParam t : ℝ))) := exp_lift f _
    _ = f (fullPeriodExp t) := congrArg f (congrArg Circle.exp harg)

@[simp] theorem periodLift_endpoint (f : C(Circle, Circle)) :
    periodLift f periodEnd = periodLift f periodStart +
      (winding f : ℝ) * (2 * Real.pi) := by
  simpa only [periodLift_start, periodLift_end] using lift_endpoint f

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

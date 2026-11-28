module

public import StableAdams.Topology.Circle.PowerMapHomotopy
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Winding of the integer-power circle loops

The explicit real lift of `z ↦ z ^ k` has endpoint shift `k` periods.
Uniqueness of a lift over one connected period identifies this shift with
the winding integer defined using Mathlib's exponential covering.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

private theorem powerPeriodLift_eq_periodLift (k : ℤ) :
    powerPeriodLift k = periodLift (powerLoop k) := by
  have : PreconnectedSpace PeriodInterval :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hstart : periodLift (powerLoop k) periodStart = 0 := by
    rw [periodLift_start]
    unfold lift
    rw [Circle.isCoveringMap_exp.liftPath_zero]
    apply Circle.arg_eq_zero.mpr
    simp [powerLoop]
  have hfun : (fun t : PeriodInterval => powerPeriodLift k t) =
      (fun t : PeriodInterval => periodLift (powerLoop k) t) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (powerPeriodLift k).continuous (periodLift (powerLoop k)).continuous
      ?_ periodStart ?_
    · funext t
      exact (exp_powerPeriodLift k t).trans
        (exp_periodLift (powerLoop k) t).symm
    · simpa [powerPeriodLift, periodStart] using hstart.symm
  ext t
  exact congrFun hfun t

/-- The winding integer of the complex-circle power map is its exponent. -/
theorem winding_powerLoop (k : ℤ) : winding (powerLoop k) = k := by
  have h := periodLift_endpoint (powerLoop k)
  rw [← powerPeriodLift_eq_periodLift k] at h
  have hcanonical := powerPeriodLift_endpoint k
  have hreal : (winding (powerLoop k) : ℝ) = (k : ℝ) := by
    apply mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact add_left_cancel (h.symm.trans hcanonical)
  exact_mod_cast hreal

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

/-!
# The two scalar Cauchy kernels for nested Riesz contours

The inner point is enclosed by the outer contour. Reversing the integration
order leaves the pole outside the inner disk, so its integral vanishes. These
are the scalar kernel identities used with the finite-matrix resolvent
identity in the nonnormal Riesz projector calculation.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

/-- The Cauchy kernel with its pole inside the circle has integral `2πi`. -/
theorem outerCircle_sub_inv_eq_two_pi_i
    {w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball 0 R) :
    (∮ z in C(0, R), (z - w)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I :=
  circleIntegral.integral_sub_inv_of_mem_ball hw

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Matrix-valued Cauchy transform inside an outer circle

The transform of an arbitrary matrix-valued circle-integrable boundary function
is holomorphic inside the circle, regardless of any singularities of that
function in the disk. Fixed matrix multipliers commute with the Bochner
circle integral by complex linearity.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem circleIntegral_comp_clm
    (L : Matrix κ κ ℂ →L[ℂ] Matrix κ κ ℂ)
    (F : ℂ → Matrix κ κ ℂ) {c : ℂ} {R : ℝ}
    (hF : CircleIntegrable F c R) :
    (∮ z in C(c, R), L (F z)) = L (∮ z in C(c, R), F z) := by
  have hfun :
      (fun θ : ℝ => deriv (circleMap c R) θ • L (F (circleMap c R θ))) =
      (fun θ : ℝ => L (deriv (circleMap c R) θ • F (circleMap c R θ))) := by
    funext θ
    exact (L.map_smul (deriv (circleMap c R) θ) (F (circleMap c R θ))).symm
  simp only [circleIntegral, hfun]
  exact L.intervalIntegral_comp_comm hF.out

/-- A fixed right matrix multiplier moves through the contour integral. -/
theorem circleIntegral_matrix_mul_right
    (F : ℂ → Matrix κ κ ℂ) (B : Matrix κ κ ℂ) {c : ℂ} {R : ℝ}
    (hF : CircleIntegrable F c R) :
    (∮ z in C(c, R), F z * B) = (∮ z in C(c, R), F z) * B := by
  have h := circleIntegral_comp_clm
    ((ContinuousLinearMap.mul ℂ (Matrix κ κ ℂ)).flip B) F hF
  change (∮ z in C(c, R), F z * B) = (∮ z in C(c, R), F z) * B at h
  exact h

/-- A fixed left matrix multiplier moves through the contour integral. -/
theorem circleIntegral_matrix_mul_left
    (F : ℂ → Matrix κ κ ℂ) (B : Matrix κ κ ℂ) {c : ℂ} {R : ℝ}
    (hF : CircleIntegrable F c R) :
    (∮ z in C(c, R), B * F z) = B * (∮ z in C(c, R), F z) := by
  have h := circleIntegral_comp_clm
    (ContinuousLinearMap.mul ℂ (Matrix κ κ ℂ) B) F hF
  change (∮ z in C(c, R), B * F z) = B * (∮ z in C(c, R), F z) at h
  exact h

private theorem outerCauchyTransform_differentiableAt
    (F : ℂ → Matrix κ κ ℂ) {R : ℝ}
    (hF : CircleIntegrable F 0 R) {w : ℂ} (hw : ‖w‖ < R) :
    DifferentiableAt ℂ
      (fun w : ℂ => ∮ z in C(0, R), (z - w)⁻¹ • F z) w := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  have hnot : w ∉ Metric.sphere (0 : ℂ) |R| := by
    intro hs
    have heq : ‖w‖ = |R| := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hs
    rw [abs_of_pos hR] at heq
    exact (ne_of_lt hw) heq
  exact (Complex.hasDerivAt_circleIntegral_sub_inv_smul hF hnot).differentiableAt

/-- The outer-boundary Cauchy transform is continuous on the closed
unit disk when the outer radius exceeds one. -/
theorem outerCauchyTransform_continuousOn_closedUnitBall
    (F : ℂ → Matrix κ κ ℂ) {R : ℝ}
    (hF : CircleIntegrable F 0 R) (hR : 1 < R) :
    ContinuousOn
      (fun w : ℂ => ∮ z in C(0, R), (z - w)⁻¹ • F z)
      (Metric.closedBall (0 : ℂ) 1) := by
  intro w hw
  have hle : ‖w‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  exact (outerCauchyTransform_differentiableAt F hF (by linarith)).continuousAt.continuousWithinAt

/-- The outer-boundary Cauchy transform integrates to zero on every strictly
smaller unit circle. No holomorphicity is required of `F` inside the outer
disk; circle integrability of its boundary values suffices. -/
theorem outerCauchyTransform_unitCircleIntegral_eq_zero
    (F : ℂ → Matrix κ κ ℂ) {R : ℝ}
    (hF : CircleIntegrable F 0 R) (hR : 1 < R) :
    (∮ w in C(0, 1),
      ∮ z in C(0, R), (z - w)⁻¹ • F z) = 0 := by
  let G : ℂ → Matrix κ κ ℂ :=
    fun w => ∮ z in C(0, R), (z - w)⁻¹ • F z
  have hc : ContinuousOn G (Metric.closedBall (0 : ℂ) 1) :=
    outerCauchyTransform_continuousOn_closedUnitBall F hF hR
  have hd : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ (∅ : Set ℂ),
      DifferentiableAt ℂ G w := by
    intro w hw
    have hle : ‖w‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw.1
    exact outerCauchyTransform_differentiableAt F hF (by linarith)
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (by norm_num) Set.countable_empty hc hd

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

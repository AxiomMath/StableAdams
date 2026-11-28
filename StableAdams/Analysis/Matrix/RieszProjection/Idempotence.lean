module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.InvertibleAnnulus
import StableAdams.Analysis.Matrix.RieszProjection.OuterCauchyTransform
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.CommuteCoefficient
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Holomorphic
import StableAdams.Analysis.Matrix.RieszProjection.NestedCircleKernel
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Idempotence of the nonnormal normalized-pencil Riesz matrix

The pseudoresolvent identity, an outer contour deformation, and analyticity
of the outer-boundary Cauchy transform prove idempotence without normality,
diagonalization, or interchange of two contour integrals.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Divide the pseudoresolvent identity by `z-w`. This holds for arbitrary
complex matrices at distinct invertible pencil values. -/
theorem normalizedPencil_resolvent_mul_eq_cauchy_difference
    (A : Matrix κ κ ℂ) (z w : ℂ)
    (hz : IsUnit (1 + (z - 1) • A))
    (hw : IsUnit (1 + (w - 1) • A)) (hzw : z ≠ w) :
    ((1 + (z - 1) • A)⁻¹ * A) * ((1 + (w - 1) • A)⁻¹ * A) =
      (z - w)⁻¹ • ((1 + (w - 1) • A)⁻¹ * A) -
        (z - w)⁻¹ • ((1 + (z - 1) • A)⁻¹ * A) := by
  let F : ℂ → Matrix κ κ ℂ := fun u => (1 + (u - 1) • A)⁻¹ * A
  have hp : F z - F w = (w - z) • (F z * F w) :=
    normalizedPencil_resolvent_sub A z w hz hw
  have hdiff : F w - F z = (z - w) • (F z * F w) := by
    calc
      F w - F z = -(F z - F w) := by abel
      _ = -((w - z) • (F z * F w)) := by rw [hp]
      _ = (z - w) • (F z * F w) := by rw [← neg_smul, neg_sub]
  have hsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
  change F z * F w = (z - w)⁻¹ • F w - (z - w)⁻¹ • F z
  calc
    F z * F w = (z - w)⁻¹ • ((z - w) • (F z * F w)) := by simp [hsub]
    _ = (z - w)⁻¹ • (F w - F z) := by rw [← hdiff]
    _ = (z - w)⁻¹ • F w - (z - w)⁻¹ • F z := smul_sub ..

private theorem normalizedPencil_resolvent_continuousOn_circle
    (A : Matrix κ κ ℂ) {R : ℝ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      IsUnit (1 + (z - 1) • A)) :
    ContinuousOn
      (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A)
      (Metric.sphere (0 : ℂ) R) := by
  intro z hz
  exact (differentiableAt_normalizedPencil_resolvent A z
    (h z hz)).continuousAt.continuousWithinAt

private theorem normalizedPencil_resolvent_circleIntegrable
    (A : Matrix κ κ ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      IsUnit (1 + (z - 1) • A)) :
    CircleIntegrable
      (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A) 0 R :=
  (normalizedPencil_resolvent_continuousOn_circle A h).circleIntegrable hR

/-- Integrating the divided pseudoresolvent identity on an outer circle gives
one fixed-multiplier term and one Cauchy transform. -/
theorem normalizedPencil_outer_resolvent_product_integral
    (A : Matrix κ κ ℂ) {R : ℝ} (hR : 0 < R)
    (hunitR : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      IsUnit (1 + (z - 1) • A))
    (w : ℂ) (hwball : w ∈ Metric.ball (0 : ℂ) R)
    (hwunit : IsUnit (1 + (w - 1) • A)) :
    (∮ z in C(0, R), (1 + (z - 1) • A)⁻¹ * A) *
      ((1 + (w - 1) • A)⁻¹ * A) =
      (2 * (Real.pi : ℂ) * Complex.I) • ((1 + (w - 1) • A)⁻¹ * A) -
        (∮ z in C(0, R),
          (z - w)⁻¹ • ((1 + (z - 1) • A)⁻¹ * A)) := by
  let F : ℂ → Matrix κ κ ℂ := fun u => (1 + (u - 1) • A)⁻¹ * A
  have hFcont : ContinuousOn F (Metric.sphere (0 : ℂ) R) :=
    normalizedPencil_resolvent_continuousOn_circle A hunitR
  have hFint : CircleIntegrable F 0 R := hFcont.circleIntegrable hR.le
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) R, z - w ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (ne_of_lt hwball))
  have hs : ContinuousOn (fun z : ℂ => (z - w)⁻¹)
      (Metric.sphere (0 : ℂ) R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hfirst : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ • F w) 0 R :=
    (hs.smul continuousOn_const).circleIntegrable hR.le
  have hsecond : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ • F z) 0 R :=
    (hs.smul hFcont).circleIntegrable hR.le
  have hpoint : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      F z * F w = (z - w)⁻¹ • F w - (z - w)⁻¹ • F z := by
    intro z hz
    exact normalizedPencil_resolvent_mul_eq_cauchy_difference A z w
      (hunitR z hz) hwunit (sub_ne_zero.mp (hne z hz))
  change (∮ z in C(0, R), F z) * F w =
    (2 * (Real.pi : ℂ) * Complex.I) • F w -
      (∮ z in C(0, R), (z - w)⁻¹ • F z)
  calc
    (∮ z in C(0, R), F z) * F w =
        ∮ z in C(0, R), F z * F w :=
      (circleIntegral_matrix_mul_right F (F w) hFint).symm
    _ = ∮ z in C(0, R),
        (z - w)⁻¹ • F w - (z - w)⁻¹ • F z :=
      circleIntegral.integral_congr hR.le hpoint
    _ = (∮ z in C(0, R), (z - w)⁻¹ • F w) -
        (∮ z in C(0, R), (z - w)⁻¹ • F z) :=
      circleIntegral.integral_sub hfirst hsecond
    _ = (2 * (Real.pi : ℂ) * Complex.I) • F w -
        (∮ z in C(0, R), (z - w)⁻¹ • F z) := by
      rw [circleIntegral.integral_smul_const,
        outerCircle_sub_inv_eq_two_pi_i hwball]

/-- The outer and unit-circle resolvent integrals satisfy the unnormalized
projection equation. The outer Cauchy transform contributes zero upon the
second integration, so no Fubini interchange is required. -/
theorem normalizedPencil_outer_unit_integrals_mul
    (A : Matrix κ κ ℂ) {R : ℝ} (hR : 1 < R)
    (hunitR : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      IsUnit (1 + (z - 1) • A))
    (hunit1 : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A)) :
    (∮ z in C(0, R), (1 + (z - 1) • A)⁻¹ * A) *
        (∮ w in C(0, 1), (1 + (w - 1) • A)⁻¹ * A) =
      (2 * (Real.pi : ℂ) * Complex.I) •
        (∮ w in C(0, 1), (1 + (w - 1) • A)⁻¹ * A) := by
  let F : ℂ → Matrix κ κ ℂ := fun u => (1 + (u - 1) • A)⁻¹ * A
  let G : ℂ → Matrix κ κ ℂ :=
    fun w => ∮ z in C(0, R), (z - w)⁻¹ • F z
  have hFcont1 : ContinuousOn F (Metric.sphere (0 : ℂ) 1) :=
    normalizedPencil_resolvent_continuousOn_circle A hunit1
  have hFint1 : CircleIntegrable F 0 1 :=
    hFcont1.circleIntegrable (by norm_num)
  have hFintR : CircleIntegrable F 0 R :=
    normalizedPencil_resolvent_circleIntegrable A (by linarith) hunitR
  have hGcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1) :=
    outerCauchyTransform_continuousOn_closedUnitBall F hFintR hR
  have hGint : CircleIntegrable G 0 1 :=
    (hGcont.mono Metric.sphere_subset_closedBall).circleIntegrable (by norm_num)
  have hqFint : CircleIntegrable
      (fun w : ℂ => (2 * (Real.pi : ℂ) * Complex.I) • F w) 0 1 := by
    have hcq : ContinuousOn
        (fun _ : ℂ => (2 * (Real.pi : ℂ) * Complex.I))
        (Metric.sphere (0 : ℂ) 1) := continuousOn_const
    exact (hcq.smul hFcont1).circleIntegrable (by norm_num)
  have hpoint : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      (∮ z in C(0, R), F z) * F w =
        (2 * (Real.pi : ℂ) * Complex.I) • F w - G w := by
    intro w hw
    have hnorm : ‖w‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hwball : w ∈ Metric.ball (0 : ℂ) R := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
      linarith
    exact normalizedPencil_outer_resolvent_product_integral A (by linarith)
      hunitR w hwball (hunit1 w hw)
  change (∮ z in C(0, R), F z) * (∮ w in C(0, 1), F w) =
    (2 * (Real.pi : ℂ) * Complex.I) • (∮ w in C(0, 1), F w)
  calc
    (∮ z in C(0, R), F z) * (∮ w in C(0, 1), F w) =
        ∮ w in C(0, 1), (∮ z in C(0, R), F z) * F w :=
      (circleIntegral_matrix_mul_left F (∮ z in C(0, R), F z) hFint1).symm
    _ = ∮ w in C(0, 1),
        (2 * (Real.pi : ℂ) * Complex.I) • F w - G w :=
      circleIntegral.integral_congr (by norm_num) hpoint
    _ = (∮ w in C(0, 1), (2 * (Real.pi : ℂ) * Complex.I) • F w) -
        (∮ w in C(0, 1), G w) :=
      circleIntegral.integral_sub hqFint hGint
    _ = (2 * (Real.pi : ℂ) * Complex.I) •
        (∮ w in C(0, 1), F w) := by
      rw [circleIntegral.integral_smul,
        outerCauchyTransform_unitCircleIntegral_eq_zero F hFintR hR]
      simp

/-- The Riesz matrix of an arbitrary finite complex normalized pencil. -/
def normalizedPencilSpectralProjection (A : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    (∮ z in C(0, 1), (1 + (z - 1) • A)⁻¹ * A)

/-- The nonnormal finite normalized-pencil Riesz matrix is a genuine
idempotent whenever the pencil is invertible on the unit circle. -/
theorem normalizedPencilSpectralProjection_idempotent
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A)) :
    normalizedPencilSpectralProjection A *
      normalizedPencilSpectralProjection A =
        normalizedPencilSpectralProjection A := by
  let F : ℂ → Matrix κ κ ℂ := fun z => (1 + (z - 1) • A)⁻¹ * A
  let J : Matrix κ κ ℂ := ∮ z in C(0, 1), F z
  let q : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  obtain ⟨r, R, hrpos, hrlt, hRgt, hann⟩ :=
    normalizedPencil_exists_invertible_annulus A h
  have hunitR : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      IsUnit (1 + (z - 1) • A) := by
    intro z hz
    have hnorm : ‖z‖ = R := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    exact hann z (by linarith) hnorm.le
  have hJR : (∮ z in C(0, R), F z) = J := by
    apply normalizedPencil_resolvent_circleIntegral_eq_of_annulus A
      (by norm_num : (0 : ℝ) < 1) (le_of_lt hRgt)
    intro z hz1 hzR
    exact hann z (by linarith) hzR
  have hJ2 : J * J = q • J := by
    have hp := normalizedPencil_outer_unit_integrals_mul A hRgt hunitR h
    change (∮ z in C(0, R), F z) * J = q • J at hp
    rwa [hJR] at hp
  have hq : q ≠ 0 := by
    dsimp [q]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hnorm : q⁻¹ • (q • J) = J := by
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  change (q⁻¹ • J) * (q⁻¹ • J) = q⁻¹ • J
  calc
    (q⁻¹ • J) * (q⁻¹ • J) = q⁻¹ • (q⁻¹ • (J * J)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul]
    _ = q⁻¹ • (q⁻¹ • (q • J)) := by rw [hJ2]
    _ = q⁻¹ • J := by rw [hnorm]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

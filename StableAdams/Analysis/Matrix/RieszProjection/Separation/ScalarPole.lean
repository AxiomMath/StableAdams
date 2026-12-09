module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

set_option backward.privateInPublic true

/-!
# Location of a scalar normalized-pencil pole

For a nonzero scalar coefficient, the normalized pencil has its unique zero
at `1 - a⁻¹`. Its location relative to the unit circle is exactly the
position of the real part of `a` relative to `1/2`.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

/-- Factor the scalar normalized pencil at its unique pole. -/
theorem scalarNormalizedPencil_factor (a z : ℂ) (ha : a ≠ 0) :
    1 + (z - 1) * a = a * (z - (1 - a⁻¹)) := by
  calc
    1 + (z - 1) * a = a * z + (1 - a) := by ring
    _ = a * (z - (1 - a⁻¹)) := by
      simp [mul_sub, mul_inv_cancel₀ ha]
      ring

private theorem scalarPole_norm_sq_identity (a : ℂ) (ha : a ≠ 0) :
    ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 = ‖a‖ ^ 2 - 2 * a.re + 1 := by
  have hm : a * (1 - a⁻¹) = a - 1 := by
    calc
      a * (1 - a⁻¹) = a - a * a⁻¹ := by ring
      _ = a - 1 := by rw [mul_inv_cancel₀ ha]
  calc
    ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 = (‖a‖ * ‖1 - a⁻¹‖) ^ 2 := by ring
    _ = ‖a * (1 - a⁻¹)‖ ^ 2 := by rw [Complex.norm_mul]
    _ = ‖a - 1‖ ^ 2 := by rw [hm]
    _ = ‖a‖ ^ 2 - 2 * a.re + 1 := by
      rw [Complex.sq_norm (a - 1), Complex.sq_norm a]
      simp [Complex.normSq_apply]
      ring

/-- The pole is inside the unit disk exactly for coefficients in the
right half-plane bounded by `Re a = 1/2`. -/
theorem scalarPole_norm_lt_one_iff (a : ℂ) (ha : a ≠ 0) :
    ‖1 - a⁻¹‖ < 1 ↔ (1 / 2 : ℝ) < a.re := by
  have hq : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  have hi := scalarPole_norm_sq_identity a ha
  constructor
  · intro h
    have hs : ‖1 - a⁻¹‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (1 - a⁻¹)]
    have hm : ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 < ‖a‖ ^ 2 :=
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hs hq)
    rw [hi] at hm
    linarith
  · intro h
    have hm : ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 < ‖a‖ ^ 2 := by
      rw [hi]
      linarith
    have hs : ‖1 - a⁻¹‖ ^ 2 < 1 :=
      lt_of_mul_lt_mul_left (by simpa only [mul_one] using hm) hq.le
    nlinarith [norm_nonneg (1 - a⁻¹)]

/-- The pole is on the unit circle exactly when the coefficient lies on
the dividing real line. -/
theorem scalarPole_norm_eq_one_iff (a : ℂ) (ha : a ≠ 0) :
    ‖1 - a⁻¹‖ = 1 ↔ a.re = (1 / 2 : ℝ) := by
  have hq : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  have hi := scalarPole_norm_sq_identity a ha
  constructor
  · intro h
    rw [h] at hi
    norm_num at hi
    linarith
  · intro h
    have hm : ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 = ‖a‖ ^ 2 * 1 := by
      rw [hi, h]
      ring
    have hs : ‖1 - a⁻¹‖ ^ 2 = 1 :=
      (mul_left_cancel₀ (ne_of_gt hq)) (by simpa using hm)
    nlinarith [norm_nonneg (1 - a⁻¹)]

/-- The pole is outside the closed unit disk exactly for coefficients in
the left half-plane bounded by `Re a = 1/2`. -/
theorem scalarPole_norm_gt_one_iff (a : ℂ) (ha : a ≠ 0) :
    1 < ‖1 - a⁻¹‖ ↔ a.re < (1 / 2 : ℝ) := by
  have hq : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  have hi := scalarPole_norm_sq_identity a ha
  constructor
  · intro h
    have hs : 1 < ‖1 - a⁻¹‖ ^ 2 := by
      nlinarith [norm_nonneg (1 - a⁻¹)]
    have hm : ‖a‖ ^ 2 < ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 :=
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hs hq)
    rw [hi] at hm
    linarith
  · intro h
    have hm : ‖a‖ ^ 2 < ‖a‖ ^ 2 * ‖1 - a⁻¹‖ ^ 2 := by
      rw [hi]
      linarith
    have hs : 1 < ‖1 - a⁻¹‖ ^ 2 :=
      lt_of_mul_lt_mul_left (by simpa only [mul_one] using hm) hq.le
    nlinarith [norm_nonneg (1 - a⁻¹)]


/-- A scalar normalized pencil with nonzero boundary has no coefficient on
the dividing real line. -/
theorem scalarNormalizedPencil_boundary_re_ne_half (a : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 1 + (z - 1) * a ≠ 0) :
    a.re ≠ (1 / 2 : ℝ) := by
  intro he
  have ha : a ≠ 0 := by
    intro hzero
    simp [hzero] at he
  have hp : ‖1 - a⁻¹‖ = 1 := (scalarPole_norm_eq_one_iff a ha).2 he
  have hzero : 1 + ((1 - a⁻¹) - 1) * a = 0 := by
    rw [scalarNormalizedPencil_factor a (1 - a⁻¹) ha]
    simp
  exact h (1 - a⁻¹) hp hzero

/-- The scalar resolvent integrand is the Cauchy kernel at the pencil's
unique pole. This identity also holds at the pole because inversion sends
zero to zero. -/
theorem scalarNormalizedPencil_integrand_eq_sub_inv (a z : ℂ) (ha : a ≠ 0) :
    (1 + (z - 1) * a)⁻¹ * a = (z - (1 - a⁻¹))⁻¹ := by
  rw [scalarNormalizedPencil_factor a z ha, mul_inv_rev]
  simp [ha, mul_comm]

private theorem exteriorCircle_sub_inv_eq_zero (p : ℂ) (hp : 1 < ‖p‖) :
    (∮ z in C(0, 1), (z - p)⁻¹) = 0 := by
  have hpclosed : p ∉ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (not_le_of_gt hp)
  have hnz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z - p ≠ 0 := by
    intro z hz hzero
    have hzp : z = p := sub_eq_zero.mp hzero
    exact hpclosed (hzp ▸ hz)
  have hcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹)
      (Metric.closedBall 0 1) := by
    have hlin : ContinuousOn (fun z : ℂ => z - p)
        (Metric.closedBall 0 1) :=
      (continuous_id.sub continuous_const).continuousOn
    exact hlin.inv₀ hnz
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun z : ℂ => (z - p)⁻¹) z := by
    intro z hz
    have hzclosed : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      Metric.ball_subset_closedBall hz.1
    have hlin : DifferentiableAt ℂ (fun z : ℂ => z - p) z :=
      differentiableAt_id.sub (differentiableAt_const p)
    exact hlin.inv (hnz z hzclosed)
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (by norm_num) Set.countable_empty hcont hdiff

/-- The normalized scalar contour integral is one on the right spectral
half-plane and zero on the left spectral half-plane. -/
theorem scalarNormalizedPencil_integral (a : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 1 + (z - 1) * a ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(0, 1), (1 + (z - 1) * a)⁻¹ * a) =
        if (1 / 2 : ℝ) < a.re then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [circleIntegral]
  have hInt :
      (∮ z in C(0, 1), (1 + (z - 1) * a)⁻¹ * a) =
        ∮ z in C(0, 1), (z - (1 - a⁻¹))⁻¹ := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z _
    exact scalarNormalizedPencil_integrand_eq_sub_inv a z ha
  rw [hInt]
  by_cases hr : (1 / 2 : ℝ) < a.re
  · have hp : (1 - a⁻¹) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (scalarPole_norm_lt_one_iff a ha).2 hr
    simp only [hr, ↓reduceIte]
    rw [circleIntegral.integral_sub_inv_of_mem_ball hp]
    have hq : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact inv_mul_cancel₀ hq
  · have hne : a.re ≠ (1 / 2 : ℝ) :=
      scalarNormalizedPencil_boundary_re_ne_half a h
    have hl : a.re < (1 / 2 : ℝ) :=
      lt_of_le_of_ne (le_of_not_gt hr) hne
    have hp : 1 < ‖1 - a⁻¹‖ := (scalarPole_norm_gt_one_iff a ha).2 hl
    simp only [hr, ↓reduceIte]
    rw [exteriorCircle_sub_inv_eq_zero _ hp]
    simp


/-- A scalar coefficient away from the dividing real line has an
invertible normalized pencil at every unit-circle point. -/
theorem scalarNormalizedPencil_nonzero_of_re_ne_half
    (a z : ℂ) (ha : a.re ≠ (1 / 2 : ℝ)) (hz : ‖z‖ = 1) :
    1 + (z - 1) * a ≠ 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  intro hzero
  have hfactor := scalarNormalizedPencil_factor a z ha0
  rw [hzero] at hfactor
  have hzpole : z = 1 - a⁻¹ := by
    have hmul : a * (z - (1 - a⁻¹)) = 0 := hfactor.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0)
  have hp : ‖1 - a⁻¹‖ = 1 := by rw [← hzpole]; exact hz
  exact ha ((scalarPole_norm_eq_one_iff a ha0).mp hp)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

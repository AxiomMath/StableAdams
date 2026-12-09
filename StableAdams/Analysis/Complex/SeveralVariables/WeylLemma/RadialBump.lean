module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# A radial bump on `ℂ` and its moments

* `bumpC w = expNegInvGlue (1 - ‖w‖²)`: smooth, nonnegative, positive exactly on the unit disc,
  radial.
* **`integral_pow_mul_radial`**: for a radial `g` (`g (a * w) = g w` whenever `‖a‖ = 1`) and `k ≥ 1`,
  `∫ wᵏ g(w) dw = 0`. Rotating by `a = exp(πi/k)`, which preserves Lebesgue measure, changes the
  integral by the factor `aᵏ = -1`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Real

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- The radial bump on `ℂ`. -/
def bumpC (w : ℂ) : ℝ := expNegInvGlue (1 - ‖w‖ ^ 2)

lemma contDiff_bumpC : ContDiff ℝ ∞ bumpC :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma bumpC_nonneg (w : ℂ) : 0 ≤ bumpC w := expNegInvGlue.nonneg _

lemma bumpC_eq_zero {w : ℂ} (hw : 1 ≤ ‖w‖) : bumpC w = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [norm_nonneg w])

lemma bumpC_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < bumpC w :=
  expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg w])

lemma bumpC_radial {v w : ℂ} (h : ‖v‖ = ‖w‖) : bumpC v = bumpC w := by
  simp only [bumpC, h]

lemma hasCompactSupport_bumpC : HasCompactSupport bumpC :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun w hw => bumpC_eq_zero (by
    rw [mem_closedBall, dist_zero_right, not_le] at hw; exact hw.le)

lemma integrable_bumpC : Integrable bumpC :=
  contDiff_bumpC.continuous.integrable_of_hasCompactSupport hasCompactSupport_bumpC

lemma integral_bumpC_pos : 0 < ∫ w, bumpC w := by
  rw [integral_pos_iff_support_of_nonneg bumpC_nonneg integrable_bumpC]
  refine lt_of_lt_of_le (measure_ball_pos volume (0 : ℂ) one_pos) (measure_mono fun w hw => ?_)
  rw [mem_ball, dist_zero_right] at hw
  exact (bumpC_pos hw).ne'

/-- **Vanishing moments of radial functions.** -/
theorem integral_pow_mul_radial {g : ℂ → ℂ} (hg : ∀ a w : ℂ, ‖a‖ = 1 → g (a * w) = g w) {k : ℕ}
    (hk : 1 ≤ k) : ∫ w, w ^ k * g w = 0 := by
  set a : ℂ := Complex.exp (π * Complex.I / k)
  have ha : ‖a‖ = 1 := by
    rw [Complex.norm_exp]
    have : (π * Complex.I / k).re = 0 := by simp [Complex.div_re]
    rw [this, Real.exp_zero]
  have hak : a ^ k = -1 := by
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [show (k : ℂ) * (π * Complex.I / k) = π * Complex.I by field_simp]
    exact Complex.exp_pi_mul_I
  set c : Circle := ⟨a, by simpa [Submonoid.unitSphere, mem_sphere_iff_norm] using ha⟩
  have hrot : ∀ w, rotation c w = a * w := fun w => rotation_apply c w
  have hmp := (rotation c).measurePreserving
  have h1 : ∫ w, (rotation c w) ^ k * g (rotation c w) = ∫ w, w ^ k * g w :=
    hmp.integral_comp (rotation c).toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun w => w ^ k * g w)
  simp only [hrot, mul_pow, hak, hg a _ ha] at h1
  have h2 : ∫ w, -1 * w ^ k * g w = -∫ w, w ^ k * g w := by
    rw [← integral_neg]; congr 1; funext w; ring
  rw [h2] at h1
  linear_combination -h1 / 2

end SCV

end StableAdams.EtaleHomotopyType

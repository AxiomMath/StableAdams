module

public import StableAdams.Analysis.Complex.Pompeiu.CauchyTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Aesop.Main
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The area mean value property and the Bergman estimate

* `integral_circle_eq`: for `f` holomorphic on `closedBall z ρ`,
  `∫_{-π}^{π} f (z + ρ e^{iθ}) dθ = 2π f(z)` (from `DiffContOnCl.circleAverage`).
* **`integral_ball_eq`** (area mean value): for `f` holomorphic on `closedBall z r`,
  `∫_{B(z, r)} f = π r² f(z)`.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped Real

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma circleMap_eq_ee (z : ℂ) (ρ θ : ℝ) : circleMap z ρ θ = z + ρ * ee θ := by
  rw [circleMap, ee_eq_exp]

/-- **The circle mean value** on `(-π, π)`. -/
lemma integral_circle_eq {f : ℂ → ℂ} {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (closedBall z ρ)) :
    ∫ θ in Ioo (-π) π, f (z + ρ * ee θ) = 2 * π * f z := by
  have hdc : DiffContOnCl ℂ f (ball z |ρ|) := by
    rw [abs_of_pos hρ]
    exact hf.diffContOnCl_ball le_rfl
  have havg := hdc.circleAverage
  rw [Real.circleAverage_def] at havg
  have hcont : Continuous fun θ : ℝ => f (z + ρ * ee θ) := by
    refine hf.continuousOn.comp_continuous (continuous_const.add
      (continuous_const.mul continuous_ee)) fun θ => ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_ee, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hper : Function.Periodic (fun θ : ℝ => f (z + ρ * ee θ)) (2 * π) := fun θ => by
    simp only [ee_eq_exp]
    congr 2
    rw [show ((θ + 2 * π : ℝ) : ℂ) * I = θ * I + 2 * π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h1 := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h1
  rw [h1]
  simp only [circleMap_eq_ee] at havg
  rw [← havg, Complex.real_smul]
  have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  push_cast
  field_simp

/-- **The area mean value property**: `∫_{B(z,r)} f = π r² f(z)` for `f` holomorphic on `closedBall z r`. -/
theorem integral_ball_eq {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) :
    ∫ w in ball z r, f w = (π * r ^ 2 : ℂ) * f z := by
  -- translate to the origin
  have htr : ∫ w in ball z r, f w = ∫ s, (ball (0 : ℂ) r).indicator (fun s => f (z + s)) s := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun w => (ball z r).indicator f w) z]
    congr 1
    funext s
    by_cases hs : s ∈ ball (0 : ℂ) r
    · have : z + s ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hs
      rw [indicator_of_mem this, indicator_of_mem hs]
    · have : z + s ∉ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hs
      rw [indicator_of_notMem this, indicator_of_notMem hs]
  rw [htr, ← Complex.integral_comp_polarCoord_symm]
  -- the polar integrand
  let H : ℝ × ℝ → ℂ := fun p => (Iio r).indicator (fun ρ => (ρ : ℂ) * f (z + ρ * ee p.2)) p.1
  have hpt : ∀ p ∈ polarCoord.target, p.1 • (ball (0 : ℂ) r).indicator (fun s => f (z + s))
      (Complex.polarCoord.symm p) = H p := fun p hp => by
    have hs : Complex.polarCoord.symm p = p.1 * ee p.2 := by
      rw [Complex.polarCoord_symm_apply]; rfl
    have hp1 : 0 < p.1 := hp.1
    have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p.1 ∈ Iio r := by
      rw [hs, mem_ball, dist_zero_right, norm_mul, norm_ee, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hp1.le, mem_Iio]
    by_cases h : p.1 < r
    · rw [indicator_of_mem (hmem.2 h)]
      simp only [H]
      rw [indicator_of_mem (show p.1 ∈ Iio r from h), hs, Complex.real_smul]
    · rw [indicator_of_notMem (fun hm => h (hmem.1 hm)), smul_zero]
      simp only [H]
      rw [indicator_of_notMem (show p.1 ∉ Iio r from h)]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpt]
  change ∫ p in polT, H p = _
  -- integrability of `H` on the polar target
  have hHc : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * f (z + p.1 * ee p.2))
      (Icc (0 : ℝ) r ×ˢ Icc (-π) π) := by
    refine (continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hf.continuousOn.comp (continuous_const.add ((continuous_ofReal.comp continuous_fst).mul
        (continuous_ee.comp continuous_snd))).continuousOn fun p hp => ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_ee, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hp.1.1]
    exact hp.1.2
  have hK : IsCompact (Icc (0 : ℝ) r ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hHint : IntegrableOn H polT := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * f (z + p.1 * ee p.2))
        (Icc (0 : ℝ) r ×ˢ Icc (-π) π) := hHc.integrableOn_compact hK
    have h2 : IntegrableOn H (Icc (0 : ℝ) r ×ˢ Icc (-π) π) := by
      refine (h1.indicator ((measurableSet_Iio (a := r)).preimage measurable_fst)).congr_fun
        (fun p _ => ?_) hK.measurableSet
      simp only [H, indicator, mem_preimage, mem_Iio]
    refine h2.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
    have hpr : ¬ p.1 < r := by
      intro hlt
      exact hp3 ⟨⟨le_of_lt hp1, hlt.le⟩, ⟨le_of_lt hp2.1, le_of_lt hp2.2⟩⟩
    simp only [H, indicator_of_notMem (show p.1 ∉ Iio r from hpr)]
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hHint)]
  -- inner integrals
  have hin : ∀ ρ ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, H (ρ, θ) =
      (Iio r).indicator (fun ρ => (ρ : ℂ) * (2 * π * f z)) ρ := fun ρ hρ => by
    by_cases h : ρ < r
    · simp only [H, indicator_of_mem (show ρ ∈ Iio r from h)]
      rw [integral_const_mul, integral_circle_eq hρ (hf.mono (closedBall_subset_closedBall h.le))]
    · simp only [H, indicator_of_notMem (show ρ ∉ Iio r from h), integral_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hin, ← integral_indicator measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator ((Iio r).indicator fun ρ => (ρ : ℂ) * (2 * π * f z)) =
      (Ioo (0 : ℝ) r).indicator fun ρ => (ρ : ℂ) * (2 * π * f z) := by
    rw [indicator_indicator, Ioi_inter_Iio]
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, integral_id]
  push_cast
  ring

lemma volume_real_ball_complex (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball z r)).toReal = π * r ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- **The Bergman estimate**: `π r² |f(z)|² ≤ ∫_{B(z,r)} |f|²` for `f` holomorphic on `closedBall z r`. -/
theorem bergman_sq {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) :
    π * r ^ 2 * ‖f z‖ ^ 2 ≤ ∫ w in ball z r, ‖f w‖ ^ 2 := by
  set c := f z
  have hint : IntegrableOn f (ball z r) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hint2 : IntegrableOn (fun w => ‖f w‖ ^ 2) (ball z r) :=
    ((hf.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hint3 : IntegrableOn (fun w => (f w * (starRingEnd ℂ) c).re) (ball z r) :=
    (hint.mul_const _).re
  have hfin : volume (ball z r) < ⊤ := measure_ball_lt_top
  have hconst : IntegrableOn (fun _ : ℂ => ‖c‖ ^ 2) (ball z r) := integrableOn_const hfin.ne
  have h0 : 0 ≤ ∫ w in ball z r, ‖f w - c‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hpt : ∀ w, ‖f w - c‖ ^ 2 = ‖f w‖ ^ 2 - 2 * (f w * (starRingEnd ℂ) c).re + ‖c‖ ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    ring
  have hexp : ∫ w in ball z r, ‖f w - c‖ ^ 2 = (∫ w in ball z r, ‖f w‖ ^ 2) -
      2 * (∫ w in ball z r, (f w * (starRingEnd ℂ) c).re) + ‖c‖ ^ 2 * (volume (ball z r)).toReal := by
    simp_rw [hpt]
    have e1 : ∫ w in ball z r, (‖f w‖ ^ 2 - 2 * (f w * (starRingEnd ℂ) c).re + ‖c‖ ^ 2) =
        (∫ w in ball z r, (‖f w‖ ^ 2 - 2 * (f w * (starRingEnd ℂ) c).re)) + ∫ w in ball z r, ‖c‖ ^ 2 :=
      integral_add (hint2.sub (hint3.const_mul 2)) hconst
    have e2 : ∫ w in ball z r, (‖f w‖ ^ 2 - 2 * (f w * (starRingEnd ℂ) c).re) =
        (∫ w in ball z r, ‖f w‖ ^ 2) - ∫ w in ball z r, 2 * (f w * (starRingEnd ℂ) c).re :=
      integral_sub hint2 (hint3.const_mul 2)
    rw [e1, e2, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (‖c‖ ^ 2)]
    rfl
  have hre : ∫ w in ball z r, (f w * (starRingEnd ℂ) c).re =
      ((∫ w in ball z r, f w) * (starRingEnd ℂ) c).re := by
    refine (integral_re (hint.mul_const ((starRingEnd ℂ) c))).trans ?_
    rw [integral_mul_const]
    rfl
  rw [integral_ball_eq hr hf] at hre
  have hcc : ((π * r ^ 2 : ℂ) * c * (starRingEnd ℂ) c).re = π * r ^ 2 * ‖c‖ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre, hcc, volume_real_ball_complex z hr.le] at hexp
  rw [hexp] at h0
  nlinarith

end Artin

end StableAdams.EtaleHomotopyType

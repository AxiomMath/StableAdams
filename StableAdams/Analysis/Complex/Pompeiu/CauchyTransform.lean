module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Cauchy transform and the `∂̄`-equation in the plane

For `F : ℂ → ℂ` let `dbar F z = ½ (∂F/∂x + i ∂F/∂y)`, computed from the real Fréchet derivative.

* `locallyIntegrable_inv`: `s ↦ s⁻¹` is locally integrable on `ℂ`;
* `cauchyT g = (1/π) · (g ⋆ s⁻¹)`, i.e. `cauchyT g z = (1/π) ∫ g t / (z - t)`;
* `contDiff_cauchyT`: for `g` smooth with compact support, `cauchyT g` is smooth;
* `dbar_cauchyT`: `dbar (cauchyT g) z = (1/π) ∫ dbar g t / (z - t)`.
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped Real ContDiff Convolution

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- The `∂/∂z̄` functional on real-linear maps `ℂ → ℂ`. -/
def dbarCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1 / 2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) +
    (I • ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ))

lemma dbarCLM_apply (φ : ℂ →L[ℝ] ℂ) : dbarCLM φ = (1 / 2 : ℂ) * (φ 1 + I * φ I) := by
  simp [dbarCLM, smul_eq_mul]
  ring

/-- **The Cauchy–Riemann operator** `∂/∂z̄`. -/
def dbar (F : ℂ → ℂ) (z : ℂ) : ℂ := dbarCLM (fderiv ℝ F z)

/-- Lebesgue measure on `ℂ` is invariant under negation. -/
instance isNegInvariant_volume_complex : (volume : Measure ℂ).IsNegInvariant := by
  constructor
  have hdet : LinearMap.det (-LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1 := by
    rw [show (-LinearMap.id : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • LinearMap.id by ext; simp, LinearMap.det_smul,
      LinearMap.det_id, Complex.finrank_real_complex]
    norm_num
  have h := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure ℂ))
    (f := -LinearMap.id) (by rw [hdet]; norm_num)
  rw [hdet] at h
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  change Measure.map Neg.neg volume = volume
  convert h using 2

/-- The Cauchy kernel. -/
def kerC (s : ℂ) : ℂ := s⁻¹

lemma locallyIntegrable_inv : LocallyIntegrable kerC (volume : Measure ℂ) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num) (Eventually.of_forall fun s => ?_)
    (measurable_inv.aestronglyMeasurable)
  rw [kerC, norm_inv, one_mul, Real.rpow_neg_one]

/-- Multiplication as a real bilinear map. -/
def mulL : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

/-- **The Cauchy transform** `cauchyT g z = (1/π) ∫ g t / (z - t)`. -/
def cauchyT (g : ℂ → ℂ) (z : ℂ) : ℂ := (1 / π : ℝ) • (g ⋆[mulL, volume] kerC) z

/-- **The Cauchy transform of a smooth compactly supported function is smooth.** -/
theorem contDiff_cauchyT {g : ℂ → ℂ} {n : ℕ∞} (hc : HasCompactSupport g) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (cauchyT g) :=
  (hc.contDiff_convolution_left mulL hg locallyIntegrable_inv).const_smul (1 / π : ℝ)

/-- **`∂̄` commutes with the Cauchy transform.** -/
theorem dbar_cauchyT {g : ℂ → ℂ} (hc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    dbar (cauchyT g) z = (1 / π : ℂ) * ∫ t, dbar g t * (z - t)⁻¹ := by
  have hd := hc.hasFDerivAt_convolution_left mulL hg locallyIntegrable_inv z
  have hT : HasFDerivAt (cauchyT g) ((1 / π : ℝ) • (fderiv ℝ g ⋆[mulL.precompL ℂ, volume] kerC) z) z :=
    hd.const_smul (1 / π : ℝ)
  rw [dbar, hT.fderiv, map_smul, convolution_def, Complex.real_smul]
  push_cast
  congr 1
  have hint : Integrable (fun t => (mulL.precompL ℂ) (fderiv ℝ g t) (kerC (z - t))) := by
    have hcd : HasCompactSupport (fderiv ℝ g) := hc.fderiv ℝ
    exact (hcd.convolutionExists_left (mulL.precompL ℂ) (hg.continuous_fderiv (by simp))
      locallyIntegrable_inv z)
  rw [← dbarCLM.integral_comp_comm hint]
  congr 1
  funext t
  rw [dbar, dbarCLM_apply, dbarCLM_apply]
  simp only [ContinuousLinearMap.precompL, mulL, kerC]
  simp [ContinuousLinearMap.mul_apply']
  ring

section pompeiu

/-- The unit vector of angle `θ`. -/
def ee (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * I

lemma ee_eq_exp (θ : ℝ) : ee θ = Complex.exp (θ * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rfl

lemma norm_ee (θ : ℝ) : ‖ee θ‖ = 1 := by rw [ee_eq_exp, Complex.norm_exp_ofReal_mul_I]

lemma ee_inv (θ : ℝ) : (ee θ)⁻¹ = Real.cos θ - Real.sin θ * I := by
  apply inv_eq_of_mul_eq_one_right
  have h : ((Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  simp only [ee]
  linear_combination h - (↑(Real.sin θ) : ℂ) ^ 2 * Complex.I_sq

lemma hasDerivAt_ee (θ : ℝ) : HasDerivAt ee (I * ee θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I
  refine (h1.add h2).congr_deriv ?_
  simp only [ee]
  rw [Complex.ofReal_neg]
  linear_combination -(↑(Real.sin θ) : ℂ) * Complex.I_sq

lemma continuous_ee : Continuous ee := continuous_iff_continuousAt.2 fun θ => (hasDerivAt_ee θ).continuousAt

lemma ee_pi : ee π = ee (-π) := by simp [ee]

variable {h : ℂ → ℂ} (hc : HasCompactSupport h) (hh : ContDiff ℝ 1 h)

include hh in
lemma hasDerivAt_radial (θ r : ℝ) :
    HasDerivAt (fun r : ℝ => h (r * ee θ)) (fderiv ℝ h (r * ee θ) (ee θ)) r := by
  have hd : DifferentiableAt ℝ h (r * ee θ) := (hh.differentiable (by simp)) _
  have hin : HasDerivAt (fun r : ℝ => (r : ℂ) * ee θ) (1 * ee θ) r :=
    ((hasDerivAt_id r).ofReal_comp).mul_const (ee θ)
  rw [one_mul] at hin
  exact hd.hasFDerivAt.comp_hasDerivAt r hin

include hh in
lemma hasDerivAt_angular (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => h (r * ee θ)) ((r : ℂ) * fderiv ℝ h (r * ee θ) (I * ee θ)) θ := by
  have hd : DifferentiableAt ℝ h (r * ee θ) := (hh.differentiable (by simp)) _
  have hin : HasDerivAt (fun θ : ℝ => (r : ℂ) * ee θ) ((r : ℂ) * (I * ee θ)) θ :=
    (hasDerivAt_ee θ).const_mul (r : ℂ)
  have := hd.hasFDerivAt.comp_hasDerivAt θ hin
  have key : (fderiv ℝ h (↑r * ee θ)) (↑r * (I * ee θ)) = ↑r * fderiv ℝ h (↑r * ee θ) (I * ee θ) := by
    rw [show (r : ℂ) * (I * ee θ) = (r : ℝ) • (I * ee θ) from (Complex.real_smul).symm, map_smul,
      Complex.real_smul]
  rw [key] at this
  exact this

/-- The radial integrand `D(r e^{iθ}) (e^{iθ})`. -/
def radI (h : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ h (p.1 * ee p.2) (ee p.2)

/-- The angular integrand `D(r e^{iθ}) (i e^{iθ})`. -/
def angI (h : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ h (p.1 * ee p.2) (I * ee p.2)

include hh in
lemma continuous_radI : Continuous (radI h) :=
  ((hh.continuous_fderiv (by simp)).comp ((continuous_ofReal.comp continuous_fst).mul
    (continuous_ee.comp continuous_snd))).clm_apply (continuous_ee.comp continuous_snd)

include hh in
lemma continuous_angI : Continuous (angI h) :=
  ((hh.continuous_fderiv (by simp)).comp ((continuous_ofReal.comp continuous_fst).mul
    (continuous_ee.comp continuous_snd))).clm_apply (continuous_const.mul (continuous_ee.comp continuous_snd))

include hc in
lemma exists_radius : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℂ, R < ‖x‖ → h x = 0 ∧ fderiv ℝ h x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have hx' : x ∉ tsupport h := fun hm => by
    have := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact absurd (lt_of_le_of_lt this (lt_of_le_of_lt (le_max_left _ _) hx)) (lt_irrefl _)
  exact ⟨image_eq_zero_of_notMem_tsupport hx',
    image_eq_zero_of_notMem_tsupport fun hm => hx' (tsupport_fderiv_subset ℝ hm)⟩

/-- The polar target. -/
abbrev polT : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-π) π

include hc in
lemma integrableOn_polT {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hz : ∀ R : ℝ, (∀ x : ℂ, R < ‖x‖ → h x = 0 ∧ fderiv ℝ h x = 0) → ∀ p : ℝ × ℝ, R < p.1 → F p = 0) :
    IntegrableOn F polT := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc
  have hK : IsCompact (Icc (0 : ℝ) R ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  refine (hF.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  apply hz R hR p
  by_contra hle
  push Not at hle
  exact hp3 ⟨⟨le_of_lt hp1, hle⟩, ⟨le_of_lt hp2.1, le_of_lt hp2.2⟩⟩

include hh in
/-- The polar form of the integrand. -/
lemma polar_integrand {p : ℝ × ℝ} (hp : 0 < p.1) :
    p.1 • (dbar h (Complex.polarCoord.symm p) * (Complex.polarCoord.symm p)⁻¹) =
      (1 / 2 : ℂ) * (radI h p + I * angI h p) := by
  have hs : Complex.polarCoord.symm p = p.1 * ee p.2 := by
    rw [Complex.polarCoord_symm_apply]; rfl
  rw [hs, dbar, dbarCLM_apply, radI, angI]
  set D := fderiv ℝ h (p.1 * ee p.2)
  have he : ee p.2 = (Real.cos p.2 : ℝ) • (1 : ℂ) + (Real.sin p.2 : ℝ) • I := by
    simp [ee, Complex.real_smul]
  have hie : I * ee p.2 = (-Real.sin p.2 : ℝ) • (1 : ℂ) + (Real.cos p.2 : ℝ) • I := by
    simp only [ee, Complex.real_smul]
    rw [Complex.ofReal_neg]
    linear_combination (↑(Real.sin p.2) : ℂ) * Complex.I_sq
  have hDe : D (ee p.2) = Real.cos p.2 * D 1 + Real.sin p.2 * D I := by
    rw [he, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hDie : D (I * ee p.2) = -Real.sin p.2 * D 1 + Real.cos p.2 * D I := by
    rw [hie, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_neg]
  rw [hDe, hDie, Complex.real_smul, mul_inv, ee_inv]
  have hr : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  linear_combination (-(↑(Real.sin p.2) : ℂ) * D I) * Complex.I_sq

end pompeiu

section pompeiuMain

variable {h : ℂ → ℂ} (hc : HasCompactSupport h) (hh : ContDiff ℝ 1 h)

lemma norm_mul_ee' (r θ : ℝ) : ‖(r : ℂ) * ee θ‖ = |r| := by
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma zero_of_large {R : ℝ} (hR : ∀ x : ℂ, R < ‖x‖ → h x = 0 ∧ fderiv ℝ h x = 0) {r θ : ℝ}
    (hr : R < r) : h (r * ee θ) = 0 ∧ fderiv ℝ h (r * ee θ) = 0 :=
  hR _ (by rw [norm_mul_ee']; exact lt_of_lt_of_le hr (le_abs_self r))

include hc hh in
lemma integrableOn_radI : IntegrableOn (radI h) polT :=
  integrableOn_polT hc (continuous_radI hh) fun _ hR p hp => by
    rw [radI, (zero_of_large hR hp).2]; rfl

include hc hh in
lemma integrableOn_angI : IntegrableOn (angI h) polT :=
  integrableOn_polT hc (continuous_angI hh) fun _ hR p hp => by
    rw [angI, (zero_of_large hR hp).2]; rfl

include hc hh in
lemma integral_radial (θ : ℝ) : ∫ r in Ioi (0 : ℝ), radI h (r, θ) = -h 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc
  have hcont : Continuous fun r : ℝ => radI h (r, θ) :=
    (continuous_radI hh).comp (continuous_id.prodMk continuous_const)
  have hint : IntegrableOn (fun r : ℝ => radI h (r, θ)) (Ioi 0) := by
    refine (hcont.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R))).of_forall_sdiff_eq_zero
      measurableSet_Ioi fun r hr => ?_
    have hrR : R < r := by
      by_contra hle; push Not at hle; exact hr.2 ⟨le_of_lt hr.1, hle⟩
    rw [radI]
    simp only
    rw [(zero_of_large hR hrR).2]; rfl
  have htend : Tendsto (fun r : ℝ => h (r * ee θ)) atTop (𝓝 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (zero_of_large hR hr).1
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r : ℝ => h (r * ee θ))
    (f' := fun r : ℝ => radI h (r, θ)) (fun r _ => hasDerivAt_radial hh θ r) hint htend
  rw [this]
  simp

include hh in
lemma integral_angular {r : ℝ} (hr : 0 < r) : ∫ θ in Ioo (-π) π, angI h (r, θ) = 0 := by
  have hcont : Continuous fun θ : ℝ => angI h (r, θ) :=
    (continuous_angI hh).comp (continuous_const.prodMk continuous_id)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hder : ∀ θ ∈ uIcc (-π) π, HasDerivAt (fun θ : ℝ => (r : ℂ)⁻¹ * h (r * ee θ))
      (angI h (r, θ)) θ := fun θ _ => by
    have := (hasDerivAt_angular hh r θ).const_mul ((r : ℂ)⁻¹)
    refine this.congr_deriv ?_
    simp only [angI]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _), ee_pi, sub_self]

include hc hh in
/-- **The Pompeiu identity** `∫ (∂h/∂z̄)(s) / s = -π h(0)` for compactly supported `C¹` functions. -/
theorem integral_dbar_mul_inv : ∫ s, dbar h s * s⁻¹ = -(π : ℂ) * h 0 := by
  have hA := integrableOn_radI hc hh
  have hB := integrableOn_angI hc hh
  rw [← Complex.integral_comp_polarCoord_symm]
  have hpt : ∫ p in polarCoord.target, p.1 • (dbar h (Complex.polarCoord.symm p) *
      (Complex.polarCoord.symm p)⁻¹) = ∫ p in polT, (1 / 2 : ℂ) * (radI h p + I * angI h p) :=
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp =>
      polar_integrand hh hp.1
  rw [hpt, integral_const_mul, integral_add hA (hB.const_mul I), integral_const_mul]
  have hrad : ∫ p in polT, radI h p = -(2 * π : ℂ) * h 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hA)]
    rw [integral_integral_swap (by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hA)]
    rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => integral_radial hc hh θ, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    rw [Complex.real_smul]
    push_cast
    ring
  have hang : ∫ p in polT, angI h p = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hB)]
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr => integral_angular hh hr]
    simp
  rw [hrad, hang]
  ring

/-- **`∂̄` of the Cauchy transform**: for `g` smooth (`C¹` suffices) with compact support,
`∂ (cauchyT g) / ∂z̄ = g`. -/
theorem dbar_cauchyT_eq {g : ℂ → ℂ} (hc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    dbar (cauchyT g) z = g z := by
  rw [dbar_cauchyT hc hg]
  -- substitute `t = z - s`, and set `k s = g (z - s)`
  let k : ℂ → ℂ := fun s => g (z - s)
  have hkc : HasCompactSupport k := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hk : ContDiff ℝ 1 k := hg.comp (contDiff_const.sub contDiff_id)
  have hdk : ∀ s, dbar k s = -dbar g (z - s) := fun s => by
    have hd : HasFDerivAt k (-(fderiv ℝ g (z - s))) s := by
      have := ((hg.differentiable (by simp)) (z - s)).hasFDerivAt.comp s
        ((hasFDerivAt_const z s).sub (hasFDerivAt_id s))
      refine this.congr_fderiv ?_
      ext v
      simp
    rw [dbar, hd.fderiv, map_neg, dbar]
  have hsub : ∫ t, dbar g t * (z - t)⁻¹ = ∫ s, dbar g (z - s) * s⁻¹ := by
    rw [← integral_sub_left_eq_self (fun t => dbar g t * (z - t)⁻¹) volume z]
    simp
  rw [hsub]
  have := integral_dbar_mul_inv hkc hk
  simp only [hdk, neg_mul, integral_neg, k, sub_zero] at this
  rw [show ∫ s, dbar g (z - s) * s⁻¹ = (π : ℂ) * g z by linear_combination -this]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end pompeiuMain

end Artin

end StableAdams.EtaleHomotopyType

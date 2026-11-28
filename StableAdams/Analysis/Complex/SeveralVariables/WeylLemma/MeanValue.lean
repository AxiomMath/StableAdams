module

public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.ProductMollifier
public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# The mean-value property against the product mollifier

**`integral_mul_molN`**: if `h` is continuous and separately holomorphic on an open set containing
the closed polydisc of radius `R` about `z`, then for `0 < ε < R`,
`∫ h(z + w) · molN ε w dw = h z`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Real

namespace StableAdams.EtaleHomotopyType

namespace SCV

variable {n : ℕ}

lemma integral_monomial_molN {ε : ℝ} (hε : 0 < ε) (α : Fin n → ℕ) :
    ∫ w : Fin n → ℂ, (∏ i, w i ^ α i) * (molN ε w : ℂ) = if α = 0 then 1 else 0 := by
  have hfac : ∀ w : Fin n → ℂ, (∏ i, w i ^ α i) * (molN ε w : ℂ) =
      ∏ i, (w i ^ α i * (bumpE ε (w i) : ℂ)) := by
    intro w
    rw [molN, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hfac]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun i (x : ℂ) => x ^ α i * (bumpE ε x : ℂ))]
  split_ifs with hα
  · subst hα
    simp only [Pi.zero_apply, pow_zero, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [integral_complex_ofReal, integral_bumpE hε, Complex.ofReal_one]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra h
      push Not at h
      exact hα (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine integral_pow_mul_radial (g := fun x => (bumpE ε x : ℂ)) (fun a w ha => ?_)
      (Nat.one_le_iff_ne_zero.2 hi)
    rw [bumpE_radial ε (v := a * w) (w := w) (by rw [norm_mul, ha, one_mul])]

/-- **The mean-value property.** -/
theorem integral_mul_molN {h : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hc : ContinuousOn h U) (hs : SepHolOn h U) {z : Fin n → ℂ} {R ε : ℝ} (hε : 0 < ε)
    (hεR : ε < R) (hsub : cpoly z (fun _ => R) ⊆ U) :
    ∫ w, h (z + w) * (molN ε w : ℂ) = h z := by
  classical
  have hR : 0 < R := hε.trans hεR
  obtain ⟨M, hM⟩ := (isCompact_cpoly z (fun _ => R)).exists_bound_of_continuousOn (hc.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z fun i => by simp [hR.le])
  set c := cauchyCoeff h z (fun _ => R)
  have hcb : ∀ α, ‖c α‖ ≤ M * ∏ i, (R ^ α i)⁻¹ := fun α =>
    norm_cauchyCoeff_le h z (fun _ => hR) hM α
  have hexp : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ < R) →
      HasSum (fun α => c α * ∏ i, w i ^ α i) (h (z + w)) := by
    intro w hw
    have := hasSum_cauchyCoeff h U hU hc hs z (fun _ => R) (fun _ => hR) hsub (z + w)
      (fun i => by simpa using hw i)
    simpa using this
  set q : ℝ := ε / R
  have hq0 : 0 ≤ q := div_nonneg hε.le hR.le
  have hq1 : q < 1 := (div_lt_one hR).2 hεR
  set F : (Fin n → ℕ) → (Fin n → ℂ) → ℂ := fun α w => c α * (∏ i, w i ^ α i) * (molN ε w : ℂ)
  set bound : (Fin n → ℕ) → (Fin n → ℂ) → ℝ := fun α w => M * (∏ i, q ^ α i) * molN ε w
  have hFb : ∀ α w, ‖F α w‖ ≤ bound α w := by
    intro α w
    by_cases hw : ∀ i, ‖w i‖ < ε
    · simp only [F, bound, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (molN_nonneg ε w)]
      refine mul_le_mul_of_nonneg_right ?_ (molN_nonneg ε w)
      have hprod : ‖∏ i, w i ^ α i‖ ≤ ∏ i, ε ^ α i := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i).le _
      calc ‖c α‖ * ‖∏ i, w i ^ α i‖ ≤ (M * ∏ i, (R ^ α i)⁻¹) * ∏ i, ε ^ α i :=
            mul_le_mul (hcb α) hprod (norm_nonneg _) (by positivity)
        _ = M * ∏ i, q ^ α i := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [div_pow, div_eq_mul_inv, mul_comm]
    · push Not at hw
      have h0 := molN_eq_zero hε hw
      simp [F, bound, h0]
  have hsumq : Summable fun α : Fin n → ℕ => ∏ i, q ^ α i := by
    have hg : ∀ i : Fin n, HasSum (fun k : ℕ => (q : ℂ) ^ k) (1 - (q : ℂ))⁻¹ := fun _ =>
      hasSum_geometric_of_norm_lt_one
        (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0] using hq1)
    have hn : ∀ i : Fin n, Summable fun k : ℕ => ‖(q : ℂ) ^ k‖ := fun _ => by
      simp_rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
      exact summable_geometric_of_lt_one hq0 hq1
    have := (hasSum_prod_pi (fun _ k => (q : ℂ) ^ k) (fun _ => (1 - (q : ℂ))⁻¹) hg hn).2
    simpa [norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0] using this
  have hlim : ∀ w, HasSum (fun α => F α w) (h (z + w) * (molN ε w : ℂ)) := by
    intro w
    by_cases hw : ∀ i, ‖w i‖ < ε
    · exact (hexp w fun i => (hw i).trans hεR).mul_right _
    · push Not at hw
      have h0 := molN_eq_zero hε hw
      simp only [F, h0, Complex.ofReal_zero, mul_zero]
      exact hasSum_zero
  have hmolc : Continuous fun w : Fin n → ℂ => (molN ε w : ℂ) :=
    Complex.continuous_ofReal.comp (contDiff_molN ε).continuous
  have hFc : ∀ α, Continuous (F α) := fun α => by
    have h1 : Continuous fun w : Fin n → ℂ => ∏ i, w i ^ α i :=
      continuous_finsetProd _ fun i _ => (continuous_apply i).pow (α i)
    exact (continuous_const.mul h1).mul hmolc
  have hint := hasSum_integral_of_dominated_convergence (μ := volume) (F := F)
    (f := fun w => h (z + w) * (molN ε w : ℂ)) bound
    (fun α => (hFc α).aestronglyMeasurable)
    (fun α => Eventually.of_forall fun w => hFb α w)
    (Eventually.of_forall fun w => (hsumq.mul_left M).mul_right _)
    (by
      have : (fun w => ∑' α : Fin n → ℕ, bound α w) =
          fun w => (M * ∑' α : Fin n → ℕ, ∏ i, q ^ α i) * molN ε w := by
        funext w; simp only [bound]; rw [tsum_mul_right, tsum_mul_left]
      rw [this]
      exact (integrable_molN hε).const_mul _)
    (Eventually.of_forall hlim)
  have hterm : ∀ α, ∫ w, F α w = if α = 0 then c 0 else 0 := by
    intro α
    simp only [F, mul_assoc]
    rw [integral_const_mul, integral_monomial_molN hε α]
    split_ifs with hα
    · subst hα; ring
    · ring
  simp_rw [hterm] at hint
  have h0 : HasSum (fun α : Fin n → ℕ => if α = 0 then c 0 else 0) (c 0) := hasSum_ite_eq 0 (c 0)
  rw [hint.unique h0]
  -- `c 0 = h z`
  have hz := hexp 0 fun i => by simpa using hR
  have hz' : HasSum (fun α : Fin n → ℕ => if α = 0 then c 0 else 0) (h z) := by
    convert hz using 1
    · funext α
      split_ifs with hα
      · subst hα; simp
      · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra hh; push Not at hh; exact hα (funext hh)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · simp
  exact h0.unique hz'

end SCV

end StableAdams.EtaleHomotopyType

module

public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# Osgood's lemma, from the evaluation of convergent series

`SeriesAnalytic` is the `K = ℂ` content of
`Analytic.analyticOnNhd_evalSeries_ball`, stated in Mathlib vocabulary.
For coefficients `c : (Fin m → ℕ) → ℂ` and a radius vector `ρ > 0` with
`∑ ‖c ν‖ ρ^ν < ∞`, the sum `x ↦ ∑' ν, c ν x^ν` is analytic on the sup-norm ball of any radius
`r ≤ min ρ`. It is an explicit hypothesis here, proved as `GermAlgebra.seriesAnalytic`,
and is not reproved.

* **`analyticOnNhd_of_sepHol`** (Osgood): under `SeriesAnalytic`, a function continuous and
  separately holomorphic on an open set of `ℂⁿ` is analytic there. The coefficients are the Cauchy
  coefficients (`hasSum_cauchyCoeff`), bounded by the Cauchy estimates (`norm_cauchyCoeff_le`).
-/

noncomputable section

open Complex Set Function Filter Topology Metric
open scoped Real NNReal

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- The evaluation-analyticity of convergent series over `ℂ`. -/
def SeriesAnalytic : Prop :=
  ∀ (m : ℕ) (c : (Fin m → ℕ) → ℂ) (ρ : Fin m → ℝ≥0), (∀ k, 0 < ρ k) →
    Summable (fun ν : Fin m → ℕ => ‖c ν‖ * ∏ k, (ρ k : ℝ) ^ ν k) →
    ∀ r : ℝ≥0, 0 < r → (∀ k, r ≤ ρ k) →
      AnalyticOnNhd ℂ (fun x : Fin m → ℂ => ∑' ν : Fin m → ℕ, c ν * ∏ k, x k ^ ν k) (ball 0 r)

lemma aux_half (R : ℝ) (hR : R ≠ 0) (m : ℕ) : (R ^ m)⁻¹ * (R / 2) ^ m = (1 / 2) ^ m := by
  rw [div_eq_mul_inv R 2, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR), one_mul,
    one_div, inv_pow]

/-- **Osgood's lemma.** -/
theorem analyticOnNhd_of_sepHol (hSA : SeriesAnalytic) {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hc : ContinuousOn f U) (hs : SepHolOn f U) :
    AnalyticOnNhd ℂ f U := by
  intro a ha
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a ha
  -- the polydisc of radius `ε / 2`
  set R : ℝ := ε / 2
  have hR : 0 < R := by positivity
  have hsub : cpoly a (fun _ => R) ⊆ U := by
    intro z hz
    apply hεU
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hz i) (by simp only [R]; linarith)
  obtain ⟨M, hM⟩ := (isCompact_cpoly a (fun _ => R)).exists_bound_of_continuousOn (hc.mono hsub)
  set c : (Fin n → ℕ) → ℂ := cauchyCoeff f a (fun _ => R)
  -- the radius `R / 2` for the coefficient summability
  set ρ : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hρ : (0 : ℝ≥0) < ρ := by change (0 : ℝ) < R / 2; positivity
  have hcb : ∀ ν, ‖c ν‖ ≤ M * ∏ i : Fin n, (R ^ ν i)⁻¹ := fun ν =>
    norm_cauchyCoeff_le f a (fun _ => hR) hM ν
  have hsum : Summable (fun ν : Fin n → ℕ => ‖c ν‖ * ∏ k : Fin n, ((ρ : ℝ)) ^ ν k) := by
    have hgeo : Summable (fun ν : Fin n → ℕ => ∏ k : Fin n, ((1 : ℝ) / 2) ^ ν k) := by
      have h1 : ∀ _ : Fin n, HasSum (fun k : ℕ => ((1 : ℂ) / 2) ^ k) (1 - (1 : ℂ) / 2)⁻¹ :=
        fun _ => hasSum_geometric_of_norm_lt_one (by norm_num)
      have h2 : ∀ _ : Fin n, Summable fun k : ℕ => ‖((1 : ℂ) / 2) ^ k‖ := fun _ => by
        simp only [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
        exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have := (hasSum_prod_pi (n := n) (fun _ k => ((1 : ℂ) / 2) ^ k) _ h1 h2).2
      simpa only [norm_prod, norm_pow, norm_div, norm_one, Complex.norm_ofNat] using this
    refine Summable.of_nonneg_of_le (fun ν => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun k _ => pow_nonneg ρ.2 _)) (fun ν => ?_) (hgeo.mul_left |M|)
    calc ‖c ν‖ * ∏ k : Fin n, (ρ : ℝ) ^ ν k
        ≤ (M * ∏ i : Fin n, (R ^ ν i)⁻¹) * ∏ k : Fin n, (ρ : ℝ) ^ ν k :=
          mul_le_mul_of_nonneg_right (hcb ν) (Finset.prod_nonneg fun k _ => pow_nonneg ρ.2 _)
      _ = M * ∏ k : Fin n, ((1 : ℝ) / 2) ^ ν k := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          exact aux_half R hR.ne' (ν k)
      _ ≤ |M| * ∏ k : Fin n, ((1 : ℝ) / 2) ^ ν k :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (Finset.prod_nonneg fun k _ => by positivity)
  have hA := hSA n c (fun _ => ρ) (fun _ => hρ) hsum ρ hρ (fun _ => le_rfl)
  -- `f` agrees near `a` with the series in `x - a`
  have hev : f =ᶠ[𝓝 a] fun z => ∑' ν : Fin n → ℕ, c ν * ∏ k, (z - a) k ^ ν k := by
    have hball : ball a (ρ : ℝ) ∈ 𝓝 a := ball_mem_nhds _ hρ
    filter_upwards [hball] with z hz
    have hz' : z ∈ opoly a (fun _ => R) := by
      intro i
      have := (dist_pi_lt_iff hρ).1 hz i
      rw [dist_eq_norm] at this
      exact lt_trans this (by change R / 2 < R; linarith)
    rw [← (hasSum_cauchyCoeff f U hU hc hs a (fun _ => R) (fun _ => hR) hsub z hz').tsum_eq]
    simp only [Pi.sub_apply, c]
  have hAa : AnalyticAt ℂ (fun z => ∑' ν : Fin n → ℕ, c ν * ∏ k, (z - a) k ^ ν k) a := by
    have h0 := hA 0 (mem_ball_self hρ)
    have hf : AnalyticAt ℂ (fun z : Fin n → ℂ => z - a) a := analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp_of_eq h0 hf (sub_self a)
  exact hAa.congr hev.symm

end SCV

end StableAdams.EtaleHomotopyType

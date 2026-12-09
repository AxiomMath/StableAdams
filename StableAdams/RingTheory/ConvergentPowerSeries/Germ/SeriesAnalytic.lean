module

public import StableAdams.RingTheory.ConvergentPowerSeries.Eval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# `SeriesAnalytic` from the evaluation of convergent series

For coefficients `c : (Fin m → ℕ) → ℂ`
and a radius vector `ρ > 0` with `∑ ‖c ν‖ ρ^ν < ∞` (over `ℝ`), the tuple sum
`x ↦ ∑' ν, c ν x^ν` is analytic on the sup-norm ball `ball 0 r` for every `0 < r ≤ min ρ`,
for every `m` including `m = 0`. Proved from `Analytic.analyticOnNhd_evalSeries_ball`
by the exponent conversion `Finsupp.equivFunOnFinite`, the conversion of real summability to a
finite `ConvNorm`, and the identification of `evalSeries` with the literal tuple sum.
-/

open MvPowerSeries Metric
open scoped ENNReal NNReal

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open Analytic

variable {m : ℕ}

/-- The power series with tuple coefficients `c`, indexed through `Finsupp.equivFunOnFinite`. -/
def tupleSeries (c : (Fin m → ℕ) → ℂ) : MvPowerSeries (Fin m) ℂ := fun ν => c ⇑ν

lemma coeff_tupleSeries (c : (Fin m → ℕ) → ℂ) (ν : Fin m →₀ ℕ) :
    coeff ν (tupleSeries c) = c ⇑ν := rfl

/-- `evalSeries` of the tuple series is the literal tuple sum. -/
lemma evalSeries_tupleSeries (c : (Fin m → ℕ) → ℂ) (x : Fin m → ℂ) :
    evalSeries (tupleSeries c) x = ∑' ν : Fin m → ℕ, c ν * ∏ k, x k ^ ν k := by
  unfold evalSeries
  simp only [coeff_tupleSeries, monomialEval_eq_prod]
  exact (Finsupp.equivFunOnFinite).tsum_eq (fun ν : Fin m → ℕ => c ν * ∏ k, x k ^ ν k)

/-- Real summability of the weighted coefficients gives a finite `ConvNorm`. -/
lemma convNorm_tupleSeries_ne_top (c : (Fin m → ℕ) → ℂ) (ρ : Fin m → ℝ≥0)
    (hs : Summable (fun ν : Fin m → ℕ => ‖c ν‖ * ∏ k, (ρ k : ℝ) ^ ν k)) :
    ConvNorm ρ (tupleSeries c) ≠ ⊤ := by
  set G : (Fin m → ℕ) → ℝ≥0 := fun ν => ‖c ν‖₊ * ∏ k, ρ k ^ ν k with hG
  have hGs : Summable G := by
    rw [← NNReal.summable_coe]
    convert hs using 1
    funext ν
    simp [hG, NNReal.coe_prod]
  have hGs' : Summable (fun ν : Fin m →₀ ℕ => G ⇑ν) :=
    (Finsupp.equivFunOnFinite.summable_iff (f := G)).2 hGs
  have heq : ConvNorm ρ (tupleSeries c) = ∑' ν : Fin m →₀ ℕ, ((G ⇑ν : ℝ≥0) : ℝ≥0∞) := by
    unfold ConvNorm
    refine tsum_congr fun ν => ?_
    simp only [coeff_tupleSeries, hG, monomialEval_eq_prod, ENNReal.coe_mul, enorm_eq_nnnorm]
  rw [heq]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 hGs'

/-- **`SeriesAnalytic`, unbundled**, for every dimension `m` (including `0`). -/
theorem seriesAnalytic :
    ∀ (m : ℕ) (c : (Fin m → ℕ) → ℂ) (ρ : Fin m → ℝ≥0), (∀ k, 0 < ρ k) →
      Summable (fun ν : Fin m → ℕ => ‖c ν‖ * ∏ k, (ρ k : ℝ) ^ ν k) →
      ∀ r : ℝ≥0, 0 < r → (∀ k, r ≤ ρ k) →
        AnalyticOnNhd ℂ (fun x : Fin m → ℂ => ∑' ν : Fin m → ℕ, c ν * ∏ k, x k ^ ν k) (ball 0 r) := by
  intro m c ρ hρ hs r hr0 hr
  have hf : ConvNorm ((⟨ρ, hρ⟩ : Radius m) : Fin m → ℝ≥0) (tupleSeries c) ≠ ⊤ :=
    convNorm_tupleSeries_ne_top c ρ hs
  have h := analyticOnNhd_evalSeries_ball (ρ := ⟨ρ, hρ⟩) hf hr0 hr
  have he : evalSeries (tupleSeries c) =
      fun x : Fin m → ℂ => ∑' ν : Fin m → ℕ, c ν * ∏ k, x k ^ ν k :=
    funext (evalSeries_tupleSeries c)
  rwa [he] at h

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra

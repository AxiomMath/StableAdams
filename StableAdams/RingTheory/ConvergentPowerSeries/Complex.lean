module

public import StableAdams.RingTheory.ConvergentPowerSeries.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.ConvergentPowerSeries.OfAnalyticAt
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic functions at `0` and convergent power series

The convergent power series theory used here is adapted from `resolutionorg/hironaka` (Apache 2.0),
commit `044d89c9455859446fc5e986667319f910e15f4b`.

For `K = ℝ` or `ℂ`, a function `f` is analytic at `0` iff it agrees near `0` with `evalSeries c`
for some `c ∈ Conv K m` (`analyticAt_iff_conv`); in particular `evalSeries c` is analytic at `0`
for every `c ∈ Conv K m` (`analyticAt_evalSeries`).

No analytic germ ring, Noetherian, Henselian, flatness or completion statement is made.
-/

open MvPowerSeries Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.ConvergentSeriesAnalyticity

open Analytic

variable {m : ℕ}

/-- The function of a convergent series is analytic at `0`. -/
theorem analyticAt_evalSeries {K : Type*} [RCLike K] {c : MvPowerSeries (Fin m) K}
    (hc : c ∈ Conv K m) : AnalyticAt K (evalSeries c) 0 := by
  obtain ⟨ρ, hρ⟩ := hc
  obtain ⟨r, hr0, hr⟩ := ρ.exists_le
  exact analyticOnNhd_evalSeries_ball hρ hr0 hr 0 (Metric.mem_ball_self (by exact_mod_cast hr0))

/-- **Evaluation / convergent-series bridge.** -/
theorem analyticAt_iff_conv {K : Type*} [RCLike K] (f : (Fin m → K) → K) :
    AnalyticAt K f 0 ↔ ∃ c ∈ Conv K m, f =ᶠ[𝓝 0] evalSeries c := by
  constructor
  · intro hf
    obtain ⟨ρ, c, hc, hfc⟩ := hf.exists_eventuallyEq_evalSeries
    refine ⟨c, ⟨ρ, hc⟩, hfc.mono fun x hx => ?_⟩
    rw [hx]; simp only [sub_zero]
  · rintro ⟨c, hc, hfc⟩
    exact (analyticAt_evalSeries hc).congr hfc.symm

end StableAdams.AlgebraicPermutativeCategories.ConvergentSeriesAnalyticity

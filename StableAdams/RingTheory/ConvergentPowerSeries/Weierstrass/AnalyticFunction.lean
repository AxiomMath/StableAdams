/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
module

public import StableAdams.RingTheory.ConvergentPowerSeries.Eval
public import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.Axis
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.Exponents
import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.Regular

/-!
# Function-level Weierstrass preparation on a product polydisc

An analytic `f` near `0 ∈ K^{m+1}` whose restriction to the `x_0`-axis is `t^d · e(t)` with
`e(0) ≠ 0` (the printed `f(0, …, 0, x_m) ∼ x_m^d`) is the function of a convergent series `F`
(`Hironaka/Analytic/ConvSeries/Bridge.lean`); the restriction of `F` to the axis is `x_0^d E`
with `E` the series of `e` (uniqueness of the coefficients of a one-variable series), so `F` is
`x_0`-regular of order `d`. Convergent preparation (`Preparation.lean`) gives
`F = U · (x_0^d + ∑ c_j x_0^{d-1-j})`; on a polydisc where all the series converge and the sum of
`U` does not vanish, evaluation is multiplicative and additive, which gives the product form
`f = u · P` on `V × D` with which Bierstone and Milman open their proof ("By the Weierstrass
preparation theorem, we can assume that `U = V × D`", [BM88, proof of Theorem 4.4, p. 24]).

This function-level form is the one used by the Taylor expansion of germs on a manifold
(`Hironaka/Manifold/Germ`) and by the local models of Oka's coherence theorem
(`Hironaka/AnalyticSpace/Oka`).

The coefficient field `K` is `ℝ` or `ℂ` (`[RCLike K]`).
-/

public section

open scoped ENNReal NNReal Topology
open MvPowerSeries Filter

namespace Analytic

variable {K : Type*} [RCLike K]

variable {m : ℕ}

/-! ### Evaluation of monomials, sums, lifts and axis restrictions -/

theorem evalSeries_add {ρ : Radius m} {f g : MvPowerSeries (Fin m) K} (hf : ConvNorm ρ f ≠ ⊤)
    (hg : ConvNorm ρ g ≠ ⊤) {x : Fin m → K} (hx : ∀ k, ‖x k‖ ≤ ρ k) :
    evalSeries (f + g) x = evalSeries f x + evalSeries g x := by
  have h := (hasSum_evalSeries hf hx).add (hasSum_evalSeries hg hx)
  have h' : HasSum (fun ν => coeff ν (f + g) * monomialEval x ν)
      (evalSeries f x + evalSeries g x) := by
    convert h using 1
    funext ν
    rw [map_add, add_mul]
  exact h'.tsum_eq

theorem monomialEval_pi_single (t : K) (ν : Fin (m + 1) →₀ ℕ) :
    monomialEval (Pi.single 0 t) ν = if ν = Finsupp.single 0 (ν 0) then t ^ ν 0 else 0 := by
  split_ifs with h
  · conv_lhs => rw [h]
    rw [monomialEval_single_pow, Pi.single_eq_same]
  · have : ∃ j, j ≠ 0 ∧ ν j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h (eq_single_zero_of_tail_eq_zero hcon)
    obtain ⟨j, hj, hνj⟩ := this
    unfold monomialEval Finsupp.prod
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hνj)
      (by simp [Pi.single_eq_of_ne hj, hνj])

/-- Evaluating the axis restriction is evaluating on the axis. -/
theorem evalSeries_axis (F : MvPowerSeries (Fin (m + 1)) K) (y : Fin 1 → K) :
    evalSeries (axis F) y = evalSeries F (Pi.single 0 (y 0)) := by
  unfold evalSeries
  refine (tsum_congr fun ν => ?_).trans (Function.Injective.tsum_eq
    (f := fun μ : Fin (m + 1) →₀ ℕ => coeff μ F * monomialEval (Pi.single 0 (y 0)) μ)
    Fin1.single_apply_injective ?_)
  · rw [coeff_axis, monomialEval_fin1, monomialEval_single_pow, Pi.single_eq_same]
  · intro μ hμ
    have hμ' : monomialEval (Pi.single (0 : Fin (m + 1)) (y 0)) μ ≠ 0 := fun h => hμ (by simp [h])
    rw [monomialEval_pi_single] at hμ'
    have hμeq : μ = Finsupp.single 0 (μ 0) := by
      by_contra h
      exact hμ' (ite_eq_right h)
    exact ⟨Finsupp.single 0 (μ 0), by
      beta_reduce
      rw [Finsupp.single_eq_same, ← hμeq]⟩

/-! ### Regularity from the axis restriction -/

/-- If `F(x_0, 0) = x_0^d E(x_0)` with `E(0) ≠ 0`, then `F` is `x_0`-regular of order `d`. -/
theorem isRegularIn_of_axis_eq {F : MvPowerSeries (Fin (m + 1)) K} {E : MvPowerSeries (Fin 1) K}
    {d : ℕ} (h : axis F = X 0 ^ d * E) (hE : constantCoeff E ≠ 0) : IsRegularIn F d := by
  rw [isRegularIn_iff]
  have key : ∀ k, coeff (Finsupp.single 0 k) F =
      if d ≤ k then coeff (Finsupp.single 0 (k - d)) E else 0 := fun k => by
    rw [← coeff_single_axis, h, X_pow_eq, coeff_monomial_mul]
    by_cases hdk : d ≤ k
    · rw [ite_eq_left (Finsupp.single_le_iff.mpr (by rwa [Finsupp.single_eq_same])),
        ite_eq_left hdk, one_mul, ← Finsupp.single_tsub]
    · rw [ite_eq_right (fun h' => hdk (by simpa using Finsupp.single_le_iff.mp h')),
        ite_eq_right hdk]
  refine ⟨fun k hk => by rw [key, ite_eq_right (not_le.mpr hk)], ?_⟩
  rw [key, ite_eq_left le_rfl, tsub_self, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  exact hE

/-! ### Preparation at function level -/

end Analytic

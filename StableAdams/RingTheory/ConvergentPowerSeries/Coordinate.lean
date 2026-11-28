/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
module

public import StableAdams.RingTheory.ConvergentPowerSeries.MajorantNorm
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import StableAdams.RingTheory.ConvergentPowerSeries.Exponent

/-!
# Coordinates as convergent series; division by a coordinate

The coordinate `x_k` as an element of `Conv K n` (`convX`), and the coefficient shift
`divX k c` with `coeff ν (divX k c) = coeff (ν + e_k) c`, which satisfies the majorant bound
`‖divX k c‖_ρ ≤ ρ_k⁻¹ ‖c‖_ρ`, so that it stays convergent; for `k = 0` it is the quotient
operator `wQ 1` of the Weierstrass theory. These are elementary facts about the local ring of
germs that Bierstone and Milman use without comment when they factor a germ into smooth factors
and monomials [BM88, proof of Theorem 4.4, pp. 24–25]; not in the sources as such.

The coefficient field `K` is `ℝ` or `ℂ` (`[RCLike K]`).
-/

@[expose] public section

open scoped ENNReal NNReal
open MvPowerSeries

namespace Analytic

variable {K : Type*} [RCLike K]

variable {n : ℕ}

variable (K) in
/-- The coordinate `x_k` as an element of `Conv K n`. -/
noncomputable def convX (k : Fin n) : Conv K n := ⟨X k, X_mem_conv k⟩

@[simp]
theorem coe_convX (k : Fin n) : (convX K k : MvPowerSeries (Fin n) K) = X k := rfl

/-! ### Division by a coordinate -/

/-- The coefficient shift `x_k⁻¹ · (terms divisible by x_k)`:
`coeff ν (divX k c) = coeff (ν + e_k) c`. -/
noncomputable def divX (k : Fin n) (c : MvPowerSeries (Fin n) K) : MvPowerSeries (Fin n) K :=
  fun ν => coeff (ν + Finsupp.single k 1) c

theorem coeff_divX (k : Fin n) (c : MvPowerSeries (Fin n) K) (ν : Fin n →₀ ℕ) :
    coeff ν (divX k c) = coeff (ν + Finsupp.single k 1) c := rfl

/-- The majorant bound `‖divX k c‖_ρ ≤ ρ_k⁻¹ ‖c‖_ρ`. -/
theorem convNorm_divX_le (ρ : Radius n) (k : Fin n) (c : MvPowerSeries (Fin n) K) :
    ConvNorm ρ (divX k c) ≤ ((ρ k)⁻¹ : ℝ≥0) * ConvNorm ρ c := by
  have key : ∀ ν : Fin n →₀ ℕ,
      monomialEval ρ ν = (ρ k)⁻¹ * monomialEval ρ (ν + Finsupp.single k 1) := fun ν => by
    rw [monomialEval_add_single, mul_comm, mul_assoc, mul_inv_cancel₀ (ρ.pos k).ne', mul_one]
  unfold ConvNorm
  calc ∑' ν, ‖coeff ν (divX k c)‖ₑ * (monomialEval ρ ν : ℝ≥0∞)
      = ((ρ k)⁻¹ : ℝ≥0) * ∑' ν : Fin n →₀ ℕ,
          (fun μ => ‖coeff μ c‖ₑ * (monomialEval ρ μ : ℝ≥0∞)) (ν + Finsupp.single k 1) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun ν => ?_
        rw [coeff_divX, key ν, ENNReal.coe_mul]
        ring
    _ ≤ _ :=
        mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective _)
          (fun μ => ‖coeff μ c‖ₑ * (monomialEval ρ μ : ℝ≥0∞)))

theorem divX_mem_conv (k : Fin n) {c : MvPowerSeries (Fin n) K} (hc : c ∈ Conv K n) :
    divX k c ∈ Conv K n := by
  obtain ⟨ρ, hρ⟩ := hc
  exact ⟨ρ, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hρ)
    (convNorm_divX_le ρ k c)⟩

end Analytic

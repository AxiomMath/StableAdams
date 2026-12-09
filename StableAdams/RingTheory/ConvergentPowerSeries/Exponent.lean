/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
module

public import StableAdams.RingTheory.ConvergentPowerSeries.Radius
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.Exponents

/-!
# Field-free lemmas of the germ theory

Lemmas about exponents and radius vectors that do not depend on the coefficient field: the weight
of a monomial under a shift of one exponent; the degree of an exponent after removing one
coordinate; the identification `ℕ ≃ (Fin 1 →₀ ℕ)` of one-variable exponents and the regrouping
of sums over exponents by degree; the coordinate swap `swapEmb k` of the index set and its action
on exponents; and the splitting `ν = partI I ν + partT I ν` of an exponent into its part on a
set `I` of coordinates and its complement, with the elementary properties used to slice a series
along a coordinate subspace. The germ theory (`Hironaka/Analytic/Germ`) imports this module.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MvPowerSeries Filter

namespace Analytic

variable {m n : ℕ}

/-! ### Shifting an exponent -/

variable {n : ℕ}

theorem monomialEval_add_single (ρ : Fin n → ℝ≥0) (ν : Fin n →₀ ℕ) (k : Fin n) :
    monomialEval ρ (ν + Finsupp.single k 1) = monomialEval ρ ν * ρ k := by
  rw [monomialEval_add, monomialEval_single_pow, pow_one]

/-! ### The degree after removing one coordinate -/

variable {n : ℕ}

/-! ### Exponents in one variable and sums regrouped by degree -/

variable {n : ℕ}

/-- `ℕ ≃ (Fin 1 →₀ ℕ)`, `d ↦ d e_0`. -/
noncomputable def natEquivFin1 : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun d := Finsupp.single 0 d
  invFun μ := μ 0
  left_inv _ := Finsupp.single_eq_same
  right_inv μ := (Fin1.eq_single μ).symm

theorem natEquivFin1_apply (d : ℕ) : natEquivFin1 d = Finsupp.single 0 d := rfl

/-- Regrouping an `ℝ≥0∞`-valued sum over exponents by degree. -/
theorem ennreal_tsum_eq_tsum_sum_degreeSet (g : (Fin n →₀ ℕ) → ℝ≥0∞) :
    ∑' ν, g ν = ∑' d : ℕ, ∑ ν ∈ degreeSet n d, g ν := by
  classical
  rw [← (Equiv.sigmaFiberEquiv fun ν : Fin n →₀ ℕ => ν.degree).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun d => ?_
  have : Fintype {ν : Fin n →₀ ℕ // ν.degree = d} :=
    Fintype.subtype (degreeSet n d) fun _ => mem_degreeSet
  rw [tsum_fintype, Finset.sum_subtype (degreeSet n d) (fun _ => mem_degreeSet) g]
  rfl

/-! ### The coordinate swap on exponents -/

variable {n : ℕ}

/-! ### Splitting an exponent along a set of coordinates -/

variable {n : ℕ}

end Analytic

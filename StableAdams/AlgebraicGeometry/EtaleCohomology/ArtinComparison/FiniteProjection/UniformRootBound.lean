module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uniform branch bounds over compact base regions

The input of the fibrewise disc retraction for curve
families: for `H ∈ ℂ[x₀, …, x_m]` in Noether position in `x₀` (unit leading coefficient of `H` as a polynomial in
`x₀` over `ℂ[x₁, …, x_m]`) and a compact `C ⊆ ℂ^m`, there is a single radius `R₀` such that `H(z) ≠ 0` whenever
`‖z₀‖ ≥ R₀` and `(z₁, …, z_m) ∈ C` (Cauchy's root bound, with coefficients bounded on `C`).

* **`root_norm_le`**: a root of a complex polynomial of degree `d` with leading coefficient `u` and lower
  coefficients bounded by `M` has norm at most `1 + d M / ‖u‖`;
* **`exists_uniform_root_bound`**.
-/

noncomputable section

open Polynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- **Cauchy's root bound.** -/
theorem root_norm_le (Q : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hQ : Q.leadingCoeff ≠ 0)
    (hM : ∀ i < Q.natDegree, ‖Q.coeff i‖ ≤ M) {z : ℂ} (hz : Q.eval z = 0) :
    ‖z‖ ≤ 1 + Q.natDegree * M / ‖Q.leadingCoeff‖ := by
  have hu : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.2 hQ
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hlt
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← leadingCoeff] at hz
  obtain ⟨d, hd⟩ : ∃ d, Q.natDegree = d + 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (n := Q.natDegree) (fun h0 => by
      rw [h0, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one] at hz
      exact hQ hz) with ⟨d, hd⟩
    exact ⟨d, hd⟩
  rw [hd] at hz hM hlt
  have heq : Q.leadingCoeff * z ^ (d + 1) = -∑ i ∈ Finset.range (d + 1), Q.coeff i * z ^ i := by
    linear_combination hz
  have hbound : ‖Q.leadingCoeff‖ * ‖z‖ ^ (d + 1) ≤ (d + 1) * M * ‖z‖ ^ d := by
    have := congrArg norm heq
    rw [norm_mul, norm_pow, norm_neg] at this
    rw [this]
    calc ‖∑ i ∈ Finset.range (d + 1), Q.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖Q.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (d + 1), M * ‖z‖ ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          have hi' : i < d + 1 := Finset.mem_range.1 hi
          exact mul_le_mul (hM i hi') (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 hi')) (by positivity) hM0
      _ = (d + 1) * M * ‖z‖ ^ d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hzd : 0 < ‖z‖ ^ d := pow_pos (zero_lt_one.trans h1) d
  have h2 : ‖Q.leadingCoeff‖ * ‖z‖ ≤ (d + 1) * M := by
    have : ‖Q.leadingCoeff‖ * ‖z‖ * ‖z‖ ^ d ≤ (d + 1) * M * ‖z‖ ^ d := by
      rw [mul_assoc, ← pow_succ']; exact hbound
    exact le_of_mul_le_mul_right this hzd
  have h3 : ‖z‖ ≤ (d + 1) * M / ‖Q.leadingCoeff‖ := by
    rw [le_div_iff₀ hu]; linarith
  push_cast at hlt
  linarith

/-- **A uniform branch bound over a compact base region.** -/
theorem exists_uniform_root_bound {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℂ)
    (hH : IsUnit (MvPolynomial.finSuccEquiv ℂ m H).leadingCoeff) {C : Set (Fin m → ℂ)} (hC : IsCompact C) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : Fin (m + 1) → ℂ, R₀ ≤ ‖z 0‖ → Fin.tail z ∈ C → MvPolynomial.eval z H ≠ 0 := by
  set P := MvPolynomial.finSuccEquiv ℂ m H
  obtain ⟨u, hu, hPu⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced (R := ℂ)).1 hH
  have hu0 : u ≠ 0 := hu.ne_zero
  -- uniform coefficient bounds on `C`
  have hb : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ C, ‖MvPolynomial.eval w (P.coeff i)‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (MvPolynomial.continuous_eval (P.coeff i)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun w hw => (hM w hw).trans (le_max_left _ _)⟩
  choose M hM0 hM using hb
  set Mt : ℝ := ∑ i ∈ Finset.range P.natDegree, M i
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => hM0 i
  refine ⟨1 + P.natDegree * Mt / ‖u‖ + 1, by positivity, fun z hz hzC hz0 => ?_⟩
  set Q := Polynomial.map (MvPolynomial.eval (Fin.tail z)) P
  have hlc : Q.leadingCoeff = u := by
    have hne : MvPolynomial.eval (Fin.tail z) P.leadingCoeff ≠ 0 := by
      rw [hPu, MvPolynomial.eval_C]; exact hu0
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hne, hPu, MvPolynomial.eval_C]
  have hdeg : Q.natDegree = P.natDegree := by
    apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
    rw [hPu, MvPolynomial.eval_C]; exact hu0
  have hQ0 : Q.eval (z 0) = 0 := by
    have := MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail z) (z 0) H
    rw [Fin.cons_self_tail] at this
    rw [← this]; exact hz0
  have hQM : ∀ i < Q.natDegree, ‖Q.coeff i‖ ≤ Mt := fun i hi => by
    rw [Polynomial.coeff_map]
    refine (hM i _ hzC).trans ?_
    rw [hdeg] at hi
    exact Finset.single_le_sum (f := M) (fun j _ => hM0 j) (Finset.mem_range.2 hi)
  have := root_norm_le Q hMt0 (by rw [hlc]; exact hu0) hQM hQ0
  rw [hlc, hdeg] at this
  linarith

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

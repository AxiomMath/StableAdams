module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Polynomially bounded holomorphic functions are polynomials

* `dslope_expansion`: an entire function is `∑_{i<n} aᵢ sⁱ + sⁿ gₙ(s)` with `gₙ` entire (iterated `dslope`);
* `entire_eq_poly_of_growth`: an entire function with `‖f s‖ ≤ C (1 + ‖s‖)^N` is a polynomial of degree `≤ N`
  (the remainder `g_{N+1}` is bounded, hence constant by Liouville, and tends to `0`);
* **`eq_poly_of_growth`**: a function holomorphic off a finite set `S` with the same growth bound there agrees off
  `S` with a polynomial of degree `≤ N` (removable singularities, one point at a time).
-/

open Filter Topology Metric

namespace StableAdams.AlgebraicPermutativeCategories

namespace PolyGrowth

/-- The iterated `dslope` remainders at `0`. -/
noncomputable def rem (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n + 1 => dslope (rem f n) 0

lemma differentiable_rem {f : ℂ → ℂ} (hf : Differentiable ℂ f) : ∀ n, Differentiable ℂ (rem f n)
  | 0 => hf
  | n + 1 => by
    have h := (Complex.differentiableOn_dslope (f := rem f n) (s := Set.univ) (c := 0) Filter.univ_mem).2
      (differentiable_rem hf n).differentiableOn
    exact fun z => (h z (Set.mem_univ z)).differentiableAt Filter.univ_mem

/-- The Taylor-type polynomial `∑_{i<n} (rem f i 0) Xⁱ`. -/
noncomputable def taylor (f : ℂ → ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range n, Polynomial.C (rem f i 0) * Polynomial.X ^ i

lemma natDegree_taylor_lt (f : ℂ → ℂ) (n : ℕ) : (taylor f (n + 1)).natDegree ≤ n := by
  unfold taylor
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

/-- **The expansion** `f = ∑_{i<n} aᵢ sⁱ + sⁿ · rem f n`. -/
theorem dslope_expansion (f : ℂ → ℂ) : ∀ (n : ℕ) (s : ℂ), f s = (taylor f n).eval s + s ^ n * rem f n s
  | 0, s => by simp [taylor, rem]
  | n + 1, s => by
    have h := dslope_expansion f n s
    have hs : rem f n s = rem f n 0 + s * rem f (n + 1) s := by
      have := sub_smul_dslope (rem f n) 0 s
      simp only [sub_zero, smul_eq_mul] at this
      show _ = _ + s * dslope (rem f n) 0 s
      rw [this]; ring
    rw [h, hs, taylor, taylor, Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

lemma norm_eval_le (p : Polynomial ℂ) {N : ℕ} (hp : p.natDegree ≤ N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, ‖p.eval s‖ ≤ D * (1 + ‖s‖) ^ N := by
  refine ⟨∑ i ∈ Finset.range (N + 1), ‖p.coeff i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun s => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖s‖ ^ i ≤ (1 + ‖s‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    _ ≤ (1 + ‖s‖) ^ N := pow_le_pow_right₀ (by linarith [norm_nonneg s])
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- **An entire function of polynomial growth is a polynomial.** -/
theorem entire_eq_poly_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {N : ℕ}
    (hb : ∀ s, ‖f s‖ ≤ C * (1 + ‖s‖) ^ N) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ ∀ s, f s = p.eval s := by
  refine ⟨taylor f (N + 1), natDegree_taylor_lt f N, fun s => ?_⟩
  set g := rem f (N + 1)
  have hg : Differentiable ℂ g := differentiable_rem hf _
  obtain ⟨D, hD, hDb⟩ := norm_eval_le (taylor f (N + 1)) (natDegree_taylor_lt f N)
  set M := (|C| + D) * 2 ^ N
  -- outside the unit ball, `‖g s‖ ≤ M / ‖s‖`
  have hout : ∀ s : ℂ, 1 ≤ ‖s‖ → ‖g s‖ ≤ M / ‖s‖ := by
    intro s hs
    have hs0 : 0 < ‖s‖ := by linarith
    have he := dslope_expansion f (N + 1) s
    have hsN : ‖s ^ (N + 1) * g s‖ ≤ (|C| + D) * (1 + ‖s‖) ^ N := by
      rw [show s ^ (N + 1) * g s = f s - (taylor f (N + 1)).eval s by rw [he]; ring]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hb s
      have h2 := hDb s
      have : C * (1 + ‖s‖) ^ N ≤ |C| * (1 + ‖s‖) ^ N :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      nlinarith
    have h1s : (1 + ‖s‖) ^ N ≤ 2 ^ N * ‖s‖ ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [norm_mul, norm_pow] at hsN
    rw [le_div_iff₀ hs0]
    have hpos : 0 < ‖s‖ ^ N := by positivity
    have key : ‖s‖ ^ N * (‖s‖ * ‖g s‖) ≤ ‖s‖ ^ N * M := by
      calc ‖s‖ ^ N * (‖s‖ * ‖g s‖) = ‖s‖ ^ (N + 1) * ‖g s‖ := by ring
        _ ≤ (|C| + D) * (1 + ‖s‖) ^ N := hsN
        _ ≤ (|C| + D) * (2 ^ N * ‖s‖ ^ N) :=
            mul_le_mul_of_nonneg_left h1s (by positivity)
        _ = ‖s‖ ^ N * M := by simp only [M]; ring
    have := le_of_mul_le_mul_left key hpos
    linarith [mul_comm ‖g s‖ ‖s‖]
  -- `g` is bounded
  have hbdd : Bornology.IsBounded (Set.range g) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuous.continuousOn
    refine isBounded_iff_forall_norm_le.2 ⟨max B (max M 0), ?_⟩
    rintro _ ⟨s, rfl⟩
    by_cases hs : ‖s‖ ≤ 1
    · exact (hB s (mem_closedBall_zero_iff.2 hs)).trans (le_max_left _ _)
    · push Not at hs
      refine (hout s hs.le).trans ?_
      refine le_trans ?_ ((le_max_left M 0).trans (le_max_right _ _))
      exact div_le_self (by positivity) hs.le
  have hconst : ∀ s, g s = g 0 := fun s => hg.apply_eq_apply_of_bounded hbdd s 0
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖g 0‖ := norm_pos_iff.2 hne
    set R := max 1 ((max M 0 + 1) / ‖g 0‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have h := hout (R : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hR1)
    rw [hconst, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    have hRgt : (max M 0 + 1) / ‖g 0‖ < R := by
      have := le_max_right 1 ((max M 0 + 1) / ‖g 0‖ + 1); linarith
    have hRpos : 0 < R := by linarith
    rw [le_div_iff₀ hRpos] at h
    rw [div_lt_iff₀ hpos] at hRgt
    nlinarith [le_max_left M 0]
  rw [dslope_expansion f (N + 1) s, show rem f (N + 1) s = 0 from (hconst s).trans hg0, mul_zero, add_zero]

/-- **Removable singularities and growth: a polynomial off a finite set.** -/
theorem eq_poly_of_growth {N : ℕ} {C : ℝ} : ∀ (S : Finset ℂ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (↑S)ᶜ →
    (∀ s ∉ S, ‖f s‖ ≤ C * (1 + ‖s‖) ^ N) →
    ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ ∀ s ∉ S, f s = p.eval s := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f hf hb
    obtain ⟨p, hp, hfp⟩ := entire_eq_poly_of_growth (f := f)
      (fun z => (hf z (by simp)).differentiableAt (by simp)) (fun s => hb s (by simp))
    exact ⟨p, hp, fun s _ => hfp s⟩
  | insert c T hcT ih =>
    intro f hf hb
    have hTc : IsOpen ((T : Set ℂ)ᶜ) := T.finite_toSet.isClosed.isOpen_compl
    obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 hTc c (by simpa using hcT)
    set f' := Function.update f c (limUnder (𝓝[≠] c) f)
    have hball : DifferentiableOn ℂ f' (ball c r) := by
      refine Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr0) ?_ ?_
      · refine hf.mono fun z hz => ?_
        simp only [Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
        exact ⟨hz.2, fun h => (hr hz.1) h⟩
      · refine ⟨C * (1 + (‖c‖ + r)) ^ N, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hzS : z ∉ insert c T := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hz.2, fun h => (hr hz.1) h⟩
        refine (hb z hzS).trans ?_
        have hzc : ‖z‖ ≤ ‖c‖ + r := by
          have := mem_ball.1 hz.1
          calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
            _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
            _ ≤ r + ‖c‖ := by rw [← dist_eq_norm]; linarith
            _ = ‖c‖ + r := add_comm _ _
        by_cases hC : 0 ≤ C
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
        · push Not at hC
          exfalso
          have := (norm_nonneg (f z)).trans (hb z hzS)
          have : C * (1 + ‖z‖) ^ N < 0 := mul_neg_of_neg_of_pos hC (by positivity)
          linarith
    have hf'T : DifferentiableOn ℂ f' (↑T)ᶜ := by
      intro z hz
      by_cases hzc : z = c
      · subst hzc
        exact (hball.differentiableAt (ball_mem_nhds _ hr0)).differentiableWithinAt
      · have hzS : z ∈ (↑(insert c T) : Set ℂ)ᶜ := by
          simp only [Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
          exact ⟨hzc, hz⟩
        have hopen : IsOpen ((↑(insert c T) : Set ℂ)ᶜ) := (insert c T).finite_toSet.isClosed.isOpen_compl
        have hd : DifferentiableAt ℂ f z := (hf z hzS).differentiableAt (hopen.mem_nhds hzS)
        have heq : f' =ᶠ[𝓝 z] f := by
          filter_upwards [isOpen_ne.mem_nhds hzc] with w hw
          exact Function.update_of_ne hw _ _
        exact (heq.differentiableAt_iff.2 hd).differentiableWithinAt
    have hb' : ∀ s ∉ T, ‖f' s‖ ≤ C * (1 + ‖s‖) ^ N := by
      intro s hs
      by_cases hsc : s = c
      · subst hsc
        have hcont : ContinuousAt f' s := (hball.differentiableAt (ball_mem_nhds _ hr0)).continuousAt
        have hlim : Tendsto (fun z => ‖f' z‖) (𝓝[≠] s) (𝓝 ‖f' s‖) :=
          (hcont.norm.tendsto).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ z in 𝓝[≠] s, ‖f' z‖ ≤ C * (1 + ‖z‖) ^ N := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds s hr0)] with z hz hzb
          rw [show f' z = f z from Function.update_of_ne hz _ _]
          apply hb
          simp only [Finset.mem_insert, not_or]; exact ⟨hz, fun h => (hr hzb) h⟩
        have hrhs : Tendsto (fun z : ℂ => C * (1 + ‖z‖) ^ N) (𝓝[≠] s) (𝓝 (C * (1 + ‖s‖) ^ N)) :=
          ((continuous_const.mul ((continuous_const.add continuous_norm).pow N)).tendsto s).mono_left
            nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto hlim hrhs hev
      · rw [show f' s = f s from Function.update_of_ne hsc _ _]
        apply hb; simp only [Finset.mem_insert, not_or]; exact ⟨hsc, hs⟩
    obtain ⟨p, hp, hfp⟩ := ih hf'T hb'
    refine ⟨p, hp, fun s hs => ?_⟩
    have hsc : s ≠ c := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    have hsT : s ∉ T := fun h => hs (Finset.mem_insert_of_mem h)
    rw [← hfp s hsT]
    exact (Function.update_of_ne hsc _ _).symm

end PolyGrowth

end StableAdams.AlgebraicPermutativeCategories

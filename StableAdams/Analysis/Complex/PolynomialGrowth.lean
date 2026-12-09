module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Entire functions of polynomial growth, and rational recognition

* `iteratedDeriv_eq_zero_of_poly_growth`: if `f` is entire with `‖f z‖ ≤ C (1 + ‖z‖)^N`, then its
  `(N+1)`-st derivative vanishes (Cauchy estimates on growing circles);
* **`eq_poly_of_poly_growth`**: such an `f` is a polynomial of degree `≤ N` (generalized Liouville);
* **`eq_div_of_poles`**: a function holomorphic off a finite set `P`, with poles of order `≤ N` at
  `P` and polynomial growth at `∞`, is `a(z) / ∏_{p ∈ P} (z - p)^N` for a polynomial `a`.
-/

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped Nat

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma tendsto_growth_ratio (a : ℝ) (N : ℕ) :
    Tendsto (fun R : ℝ => (a + R) ^ N / R ^ (N + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => (a / R + 1) ^ N) atTop (𝓝 ((0 + 1) ^ N)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).pow N
  have h2 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [div_add_one hR.ne', div_pow, pow_succ]
  field_simp

/-- **Vanishing of high derivatives under polynomial growth.** -/
theorem iteratedDeriv_eq_zero_of_poly_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {N : ℕ}
    (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) (c : ℂ) : iteratedDeriv (N + 1) f c = 0 := by
  have hC0 : 0 ≤ C := by
    have := hC 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  have hbound : ∀ R : ℝ, 0 < R →
      ‖iteratedDeriv (N + 1) f c‖ ≤ (N + 1)! * C * ((1 + ‖c‖ + R) ^ N / R ^ (N + 1)) := by
    intro R hR
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (N + 1) hR
      hf.diffContOnCl (C := C * (1 + ‖c‖ + R) ^ N) fun z hz => by
        refine (hC z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0)
        have : ‖z‖ ≤ ‖c‖ + R := by
          have h1 := norm_le_norm_add_norm_sub' z c
          rw [mem_sphere, dist_eq_norm] at hz
          linarith
        linarith
    calc ‖iteratedDeriv (N + 1) f c‖ ≤ (N + 1)! * (C * (1 + ‖c‖ + R) ^ N) / R ^ (N + 1) := h
      _ = (N + 1)! * C * ((1 + ‖c‖ + R) ^ N / R ^ (N + 1)) := by ring
  have ht : Tendsto (fun R : ℝ => (N + 1)! * C * ((1 + ‖c‖ + R) ^ N / R ^ (N + 1))) atTop (𝓝 0) := by
    have := (tendsto_growth_ratio (1 + ‖c‖) N).const_mul ((N + 1)! * C)
    rwa [mul_zero] at this
  have hle : ‖iteratedDeriv (N + 1) f c‖ ≤ 0 :=
    ge_of_tendsto ht (by filter_upwards [eventually_gt_atTop 0] with R hR using hbound R hR)
  exact norm_le_zero_iff.1 hle

/-- **Generalized Liouville**: an entire function of polynomial growth is a polynomial. -/
theorem eq_poly_of_poly_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K : ℝ} {N : ℕ}
    (hC : ∀ z, ‖f z‖ ≤ K * (1 + ‖z‖) ^ N) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ z, f z = p.eval z := by
  have h0 : iteratedDeriv (N + 1) f = 0 := funext fun c => iteratedDeriv_eq_zero_of_poly_growth hf hC c
  have hk : ∀ k, N + 1 ≤ k → iteratedDeriv k f = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_ge k (N + 1) with h | h
      · have : k = N := by omega
        subst this; exact h0
      · rw [iteratedDeriv_succ, ih h]
        funext x; simp
  let p : ℂ[X] := ∑ n ∈ Finset.range (N + 1), Polynomial.C ((n ! : ℂ)⁻¹ * iteratedDeriv n f 0) * X ^ n
  refine ⟨p, ?_, fun z => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  · rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf]
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_zero]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hk n (by omega)]
      simp

/-- **Rational recognition**: a function holomorphic off a finite set with poles of bounded order
and polynomial growth at infinity is a polynomial divided by `∏_{p ∈ P} (z - p)^N`. -/
theorem eq_div_of_poles (P : Finset ℂ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (↑P)ᶜ) {N : ℕ}
    (hpole : ∀ p ∈ P, ∃ δ > 0, ∃ M : ℝ, ∀ z, 0 < ‖z - p‖ → ‖z - p‖ < δ → ‖(z - p) ^ N * g z‖ ≤ M)
    {C R : ℝ} (hinf : ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖ ^ N) :
    ∃ a : ℂ[X], ∀ z ∉ P, g z = a.eval z / ∏ p ∈ P, (z - p) ^ N := by
  classical
  let Q : ℂ → ℂ := fun z => ∏ p ∈ P, (z - p) ^ N
  let h : ℂ → ℂ := fun z => Q z * g z
  have hQd : Differentiable ℂ Q := by
    intro z; simp only [Q]; fun_prop
  have hQne : ∀ z ∉ P, Q z ≠ 0 := fun z hz => by
    simp only [Q]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => hz (h ▸ hp))
  have hPc : IsClosed (↑P : Set ℂ) := P.finite_toSet.isClosed
  have hhd : DifferentiableOn ℂ h (↑P)ᶜ := hQd.differentiableOn.mul hg
  -- removable singularities at the points of `P`
  let H : ℂ → ℂ := fun z => if z ∈ P then limUnder (𝓝[≠] z) h else h z
  have hsep : ∀ p ∈ P, ∃ ε > 0, ∀ z, ‖z - p‖ < ε → z ∈ P → z = p := by
    intro p hp
    have hfin : ((↑(P.erase p) : Set ℂ)).Finite := (P.erase p).finite_toSet
    have hpn : p ∉ (↑(P.erase p) : Set ℂ) := by simp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl p hpn
    refine ⟨ε, hε, fun z hz hzP => by_contra fun hne => hball ?_ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hzP⟩))⟩
    rw [mem_ball, dist_eq_norm]; exact hz
  have hHd : Differentiable ℂ H := by
    intro z
    by_cases hz : z ∈ P
    · obtain ⟨δ, hδ, M, hM⟩ := hpole z hz
      obtain ⟨ε, hε, hε'⟩ := hsep z hz
      set ρ := min δ ε
      have hρ : 0 < ρ := lt_min hδ hε
      -- `h` is bounded on the punctured ball
      have hQb : ∃ K, ∀ w ∈ closedBall z ρ, ‖∏ p ∈ P.erase z, (w - p) ^ N‖ ≤ K := by
        obtain ⟨K, hK⟩ := (isCompact_closedBall z ρ).exists_bound_of_continuousOn
          (f := fun w => ∏ p ∈ P.erase z, (w - p) ^ N) (Continuous.continuousOn (by fun_prop))
        exact ⟨K, hK⟩
      obtain ⟨K, hK⟩ := hQb
      have hsplit : ∀ w, Q w = (w - z) ^ N * ∏ p ∈ P.erase z, (w - p) ^ N := fun w => by
        simp only [Q]; rw [← Finset.mul_prod_erase P _ hz]
      have hdiff : DifferentiableOn ℂ h (ball z ρ \ {z}) := hhd.mono fun w hw hwP =>
        hw.2 (hε' w (lt_of_lt_of_le (by rw [← dist_eq_norm]; exact hw.1) (min_le_right _ _)) hwP)
      have hbdd : BddAbove (norm ∘ h '' (ball z ρ \ {z})) := by
        refine ⟨K * M, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hw0 : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
        have hwδ : ‖w - z‖ < δ := lt_of_lt_of_le (by rw [← dist_eq_norm]; exact hw.1) (min_le_left _ _)
        simp only [Function.comp_apply, h, hsplit, norm_mul]
        have h1 := hK w (ball_subset_closedBall hw.1)
        have h2 := hM w hw0 hwδ
        rw [norm_mul] at h2
        calc ‖(w - z) ^ N‖ * ‖∏ p ∈ P.erase z, (w - p) ^ N‖ * ‖g w‖
            = ‖∏ p ∈ P.erase z, (w - p) ^ N‖ * (‖(w - z) ^ N‖ * ‖g w‖) := by ring
          _ ≤ K * M := mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1)
      have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds z hρ) hdiff hbdd
      have heq : H =ᶠ[𝓝 z] Function.update h z (limUnder (𝓝[≠] z) h) := by
        filter_upwards [ball_mem_nhds z hρ] with w hw
        by_cases hwz : w = z
        · subst hwz; simp [H, hz]
        · have hwP : w ∉ P := fun hwP => hwz (hε' w (lt_of_lt_of_le
            (by rw [← dist_eq_norm]; exact hw) (min_le_right _ _)) hwP)
          simp [H, hwP, Function.update_of_ne hwz]
      exact ((hupd z (mem_ball_self hρ)).differentiableAt (ball_mem_nhds z hρ)).congr_of_eventuallyEq heq
    · have heq : H =ᶠ[𝓝 z] h := by
        filter_upwards [hPc.isOpen_compl.mem_nhds hz] with w hw
        simp [H, show w ∉ P from hw]
      exact ((hhd z hz).differentiableAt (hPc.isOpen_compl.mem_nhds hz)).congr_of_eventuallyEq heq
  -- polynomial growth of `H`
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R ≤ R₀ ∧ 1 ≤ R₀ ∧ ∀ p ∈ P, ‖p‖ < R₀ := by
    refine ⟨max (max R 1) (∑ p ∈ P, ‖p‖ + 1), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), fun p hp => ?_⟩
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have := Finset.single_le_sum (f := fun p => ‖p‖) (fun p _ => norm_nonneg p) hp
    linarith
  obtain ⟨hRR, hR1, hRP⟩ := hR₀
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hHd.continuous.continuousOn
  have hC0 : ∀ z, R₀ < ‖z‖ → ‖H z‖ ≤ |C| * 2 ^ (N * P.card) * ‖z‖ ^ (N * P.card + N) := by
    intro z hz
    have hzP : z ∉ P := fun hzP => absurd (hRP z hzP) (not_lt.2 hz.le)
    simp only [H, hzP, ite_false, h, Q, norm_mul, norm_prod, norm_pow]
    have hprod : ∏ p ∈ P, ‖z - p‖ ^ N ≤ (2 * ‖z‖) ^ (N * P.card) := by
      calc ∏ p ∈ P, ‖z - p‖ ^ N ≤ ∏ p ∈ P, (2 * ‖z‖) ^ N := by
            refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => pow_le_pow_left₀
              (norm_nonneg _) ?_ N
            have := norm_sub_le z p
            have := hRP p hp
            linarith
        _ = (2 * ‖z‖) ^ (N * P.card) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
    have hg' : ‖g z‖ ≤ |C| * ‖z‖ ^ N := (hinf z (hRR.trans hz.le)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc (∏ p ∈ P, ‖z - p‖ ^ N) * ‖g z‖ ≤ (2 * ‖z‖) ^ (N * P.card) * (|C| * ‖z‖ ^ N) :=
          mul_le_mul hprod hg' (norm_nonneg _) (by positivity)
      _ = |C| * 2 ^ (N * P.card) * ‖z‖ ^ (N * P.card + N) := by rw [mul_pow, pow_add]; ring
  have hgrowth : ∀ z, ‖H z‖ ≤ (|K₀| + |C| * 2 ^ (N * P.card)) * (1 + ‖z‖) ^ (N * P.card + N) := by
    intro z
    have h1 : 1 ≤ (1 + ‖z‖) ^ (N * P.card + N) := one_le_pow₀ (by linarith [norm_nonneg z])
    have h2 : ‖z‖ ^ (N * P.card + N) ≤ (1 + ‖z‖) ^ (N * P.card + N) :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    rcases le_or_gt ‖z‖ R₀ with hz | hz
    · have := hK₀ z (by rw [mem_closedBall, dist_zero_right]; exact hz)
      calc ‖H z‖ ≤ |K₀| := this.trans (le_abs_self _)
        _ ≤ |K₀| * (1 + ‖z‖) ^ (N * P.card + N) := le_mul_of_one_le_right (abs_nonneg _) h1
        _ ≤ _ := by
          rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
    · calc ‖H z‖ ≤ |C| * 2 ^ (N * P.card) * ‖z‖ ^ (N * P.card + N) := hC0 z hz
        _ ≤ |C| * 2 ^ (N * P.card) * (1 + ‖z‖) ^ (N * P.card + N) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨a, -, ha⟩ := eq_poly_of_poly_growth hHd hgrowth
  refine ⟨a, fun z hz => ?_⟩
  have h1 : H z = Q z * g z := by simp [H, hz, h]
  rw [← ha z, h1, mul_div_cancel_left₀ _ (hQne z hz)]

end Artin

end StableAdams.EtaleHomotopyType

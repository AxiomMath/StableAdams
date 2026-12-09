module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-!
# Continuity of complex roots

For a nonzero complex polynomial `p₀` and a radius `ε` below half the separation of its roots,
every polynomial `p` of the same degree whose coefficients are close enough to those of `p₀` has,
in the open `ε`-ball about each root `z` of `p₀`, exactly as many roots (with multiplicity) as the
multiplicity of `z`, and no roots outside these balls (`roots_near`).

The proof is by compactness: a violating sequence has bounded roots (Cauchy bound), a convergent
subsequence of root enumerations, and the limit enumeration enumerates the roots of `p₀`.
-/

noncomputable section

open Polynomial Filter Topology Metric

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- The number of roots, with multiplicity, of `p` in the open ball `B(z, ε)`. -/
def ballCount (p : ℂ[X]) (z : ℂ) (ε : ℝ) : ℕ :=
  Multiset.countP (fun w => dist w z < ε) p.roots

/-- An enumeration of a multiset of known cardinality. -/
def enum {α : Type*} (m : Multiset α) {d : ℕ} (h : Multiset.card m = d) : Fin d → α :=
  fun i => m.toList.get (Fin.cast (by rw [Multiset.length_toList, h]) i)

lemma map_enum {α : Type*} (m : Multiset α) {d : ℕ} (h : Multiset.card m = d) :
    Multiset.map (enum m h) Finset.univ.val = m := by
  subst h
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList m]
  congr 1
  apply List.ext_get <;> simp [enum]

lemma eval_eq_prod (p : ℂ[X]) {d : ℕ} (hd : p.natDegree = d) (t : ℂ) :
    p.eval t = p.leadingCoeff *
      ∏ i, (t - enum p.roots (IsAlgClosed.card_roots_eq_natDegree.trans hd) i) := by
  have hc : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hc]
  rw [eval_mul, eval_C, eval_multiset_prod]
  congr 1
  conv_lhs => rw [← map_enum p.roots (hc.trans hd)]
  rw [Multiset.map_map]
  simp [Finset.prod_eq_multiset_prod]
  rfl

lemma tendsto_eval {d : ℕ} {p : ℕ → ℂ[X]} {p₀ : ℂ[X]} (hd : ∀ n, (p n).natDegree ≤ d)
    (hp0 : p₀.natDegree ≤ d)
    (hlim : ∀ k, Tendsto (fun n => (p n).coeff k) atTop (𝓝 (p₀.coeff k))) (t : ℂ) :
    Tendsto (fun n => (p n).eval t) atTop (𝓝 (p₀.eval t)) := by
  have h : ∀ q : ℂ[X], q.natDegree ≤ d → q.eval t = ∑ k ∈ Finset.range (d + 1), q.coeff k * t ^ k :=
    fun q hq => eval_eq_sum_range' (Nat.lt_succ_of_le hq) t
  simp_rw [h _ (hd _), h _ hp0]
  exact tendsto_finsetSum _ fun k _ => (hlim k).mul_const _

/-- Uniform root bound near a nonzero polynomial. -/
lemma norm_root_le {p₀ p : ℂ[X]} (hp0 : p₀ ≠ 0) (hdeg : p.natDegree = p₀.natDegree)
    (hcl : ∀ k, ‖p.coeff k - p₀.coeff k‖ < min 1 (‖p₀.leadingCoeff‖ / 2)) {a : ℂ}
    (ha : p.IsRoot a) :
    ‖a‖ ≤ (∑ k ∈ Finset.range p₀.natDegree, (‖p₀.coeff k‖ + 1)) / (‖p₀.leadingCoeff‖ / 2) + 1 := by
  have hl0 : 0 < ‖p₀.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hp0)
  have hlead : ‖p₀.leadingCoeff‖ / 2 ≤ ‖p.leadingCoeff‖ := by
    have h1 := hcl p₀.natDegree
    rw [← hdeg] at h1
    have h2 : ‖p.coeff p.natDegree - p₀.coeff p₀.natDegree‖ < ‖p₀.leadingCoeff‖ / 2 := by
      rw [hdeg] at h1 ⊢; exact lt_of_lt_of_le h1 (min_le_right _ _)
    have := norm_sub_norm_le (p₀.coeff p₀.natDegree) (p.coeff p.natDegree)
    rw [norm_sub_rev] at h2
    change ‖p₀.leadingCoeff‖ / 2 ≤ ‖p.coeff p.natDegree‖
    simp only [leadingCoeff] at *
    linarith
  have hpne : p ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero, norm_zero] at hlead; linarith
  have hc := ha.norm_lt_cauchyBound hpne
  have hcb : (cauchyBound p : ℝ) ≤
      (∑ k ∈ Finset.range p₀.natDegree, (‖p₀.coeff k‖ + 1)) / (‖p₀.leadingCoeff‖ / 2) + 1 := by
    set S := ∑ k ∈ Finset.range p₀.natDegree, (‖p₀.coeff k‖ + 1)
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    have hsup : (((Finset.range p.natDegree).sup (fun k => ‖p.coeff k‖₊) : NNReal) : ℝ) ≤ S := by
      have : (Finset.range p.natDegree).sup (fun k => ‖p.coeff k‖₊) ≤ ⟨S, hS⟩ := by
        refine Finset.sup_le fun k hk => ?_
        rw [hdeg] at hk
        change ‖p.coeff k‖ ≤ S
        refine le_trans ?_ (Finset.single_le_sum (f := fun k => ‖p₀.coeff k‖ + 1)
          (fun _ _ => by positivity) hk)
        have := norm_le_insert' (p.coeff k) (p₀.coeff k)
        have h3 := lt_of_lt_of_le (hcl k) (min_le_left _ _)
        linarith
      exact_mod_cast this
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
    have := div_le_div₀ hS hsup (by positivity) hlead
    linarith
  have : ‖a‖ < (cauchyBound p : ℝ) := by exact_mod_cast hc
  linarith

/-- **Continuity of roots.** -/
theorem roots_near {p₀ : ℂ[X]} (hp0 : p₀ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z ∈ p₀.roots, ∀ w ∈ p₀.roots, z ≠ w → 2 * ε ≤ dist z w) :
    ∃ δ > 0, ∀ p : ℂ[X], p.natDegree = p₀.natDegree → (∀ k, ‖p.coeff k - p₀.coeff k‖ < δ) →
      (∀ z ∈ p₀.roots, ballCount p z ε = p₀.roots.count z) ∧
        (∀ w ∈ p.roots, ∃ z ∈ p₀.roots, dist w z < ε) := by
  by_contra hcon
  push Not at hcon
  set d := p₀.natDegree
  have hl0 : 0 < ‖p₀.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hp0)
  let δ : ℕ → ℝ := fun n => min (1 / ((n : ℝ) + 1)) (min 1 (‖p₀.leadingCoeff‖ / 2))
  have hδ : ∀ n, 0 < δ n := fun n => lt_min (by positivity) (lt_min one_pos (by positivity))
  choose p hpd hpc hbad using fun n => hcon (δ n) (hδ n)
  have hcard : ∀ n, Multiset.card (p n).roots = d := fun n =>
    IsAlgClosed.card_roots_eq_natDegree.trans (hpd n)
  let e : ℕ → Fin d → ℂ := fun n => enum (p n).roots (hcard n)
  have he : ∀ n, Multiset.map (e n) Finset.univ.val = (p n).roots := fun n => map_enum _ _
  set B := (∑ k ∈ Finset.range d, (‖p₀.coeff k‖ + 1)) / (‖p₀.leadingCoeff‖ / 2) + 1
  have hB : ∀ n, e n ∈ closedBall (0 : Fin d → ℂ) B := by
    intro n
    rw [mem_closedBall, dist_zero_right]
    have hB0 : 0 ≤ B := by positivity
    refine (pi_norm_le_iff_of_nonneg hB0).2 fun i => ?_
    have hmem : e n i ∈ (p n).roots := by rw [← he n]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    have hne : p n ≠ 0 := fun h => by simp [h] at hmem
    exact norm_root_le hp0 (hpd n) (fun k => lt_of_lt_of_le (hpc n k) (min_le_right _ _))
      ((mem_roots hne).1 hmem)
  obtain ⟨w0, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hB
  have hcoef : ∀ k, Tendsto (fun n => (p n).coeff k) atTop (𝓝 (p₀.coeff k)) := by
    intro k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ((hpc n k).trans_le
      (min_le_left _ _)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- the limit enumeration enumerates the roots of `p₀`
  have hfac : ∀ t, p₀.eval t = p₀.leadingCoeff * ∏ i, (t - w0 i) := by
    intro t
    have h1 := (tendsto_eval (fun n => (hpd n).le) le_rfl hcoef t).comp hφ.tendsto_atTop
    have h2 : Tendsto (fun n => (p (φ n)).leadingCoeff * ∏ i, (t - e (φ n) i)) atTop
        (𝓝 (p₀.leadingCoeff * ∏ i, (t - w0 i))) := by
      refine Tendsto.mul ?_ (tendsto_finsetProd _ fun i _ =>
        tendsto_const_nhds.sub ((continuous_apply i).continuousAt.tendsto.comp hlim))
      have := (hcoef d).comp hφ.tendsto_atTop
      simp only [Function.comp_def] at this
      refine this.congr fun n => ?_
      simp [leadingCoeff, hpd]
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (eval_eq_prod (p (φ n)) (hpd (φ n)) t).symm
  have hroots0 : p₀.roots = Multiset.map w0 Finset.univ.val := by
    have hpoly : p₀ = C p₀.leadingCoeff * (Multiset.map (fun a => X - C a)
        (Multiset.map w0 Finset.univ.val)).prod := by
      apply Polynomial.funext
      intro t
      rw [hfac, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      simp [Finset.prod_eq_multiset_prod]
    conv_lhs => rw [hpoly]
    rw [roots_C_mul _ (leadingCoeff_ne_zero.2 hp0), roots_multiset_prod_X_sub_C]
  have hw0 : ∀ i, w0 i ∈ p₀.roots := fun i => by
    rw [hroots0]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hev : ∀ᶠ n in atTop, ∀ i, dist (e (φ n) i) (w0 i) < ε := by
    rw [eventually_all]
    intro i
    exact (tendsto_pi_nhds.1 hlim i).eventually (ball_mem_nhds _ hε)
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  have hgood := hN N le_rfl
  have hcount : ∀ z ∈ p₀.roots, ballCount (p (φ N)) z ε = p₀.roots.count z := by
    intro z hz
    have hiff : ∀ i, dist (e (φ N) i) z < ε ↔ w0 i = z := by
      intro i
      constructor
      · intro h
        by_contra hne
        have h3 := hsep _ (hw0 i) z hz hne
        have := dist_triangle (w0 i) (e (φ N) i) z
        rw [dist_comm (w0 i) (e (φ N) i)] at this
        have := hgood i
        linarith
      · rintro rfl; exact hgood i
    rw [ballCount, ← he, Multiset.countP_map, hroots0, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun i _ => (hiff i).trans eq_comm
  obtain ⟨w, hw, hfar⟩ := hbad (φ N) hcount
  rw [← he] at hw
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hw
  exact absurd (hgood i) (not_lt.2 (hfar _ (hw0 i)))

end StableAdams.ConnectiveComplexKTheory.SingularLocal

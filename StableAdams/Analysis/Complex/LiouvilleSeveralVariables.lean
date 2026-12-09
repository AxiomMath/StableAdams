module

public import StableAdams.Analysis.Complex.Polydisc.PowerSeries
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Liouville's theorem with polynomial growth on `ℂⁿ`

**`eq_polynomial_of_growth`**: if `F : ℂⁿ → ℂ` is continuous, separately holomorphic on `ℂⁿ`, and
satisfies `‖F z‖ ≤ C (1 + ‖z‖)^N`, then `F` is a polynomial function (of degree `≤ N`).

Fix `y`. The Cauchy expansion on the polydisc of radius `R`, grouped by total degree, expresses
`t ↦ F (t • y)` near `0` as a power series `∑ₖ a_R(k) tᵏ`, where
`a_R(k) = ∑_{|α| = k} c_R(α) y^α`. By one-variable uniqueness (`coeff_eq_zero_of_hasSum_zero`), `a_R`
does not depend on `R`. The Cauchy estimates `‖c_R(α)‖ ≤ C(1+R)^N R^{-|α|}` then force `a(k) = 0` for
`k > N`. Taking `t = 1`, `F y = ∑_{|α| ≤ N} c_1(α) y^α`.
-/

noncomputable section

open Complex Set Filter Topology Metric

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- **Uniqueness of one-variable power series coefficients.** -/
theorem coeff_eq_zero_of_hasSum_zero {b : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : Summable fun k => ‖b k‖ * ρ ^ k)
    (h : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun k => b k * t ^ k) 0) : b = 0 := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
  set r : NNReal := ⟨ρ, hρ.le⟩
  have hrad : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    have e : (fun k => ‖p k‖ * (r : ℝ) ^ k) = fun k => ‖b k‖ * ρ ^ k := by
      funext k; rw [FormalMultilinearSeries.ofScalars_norm]; rfl
    rw [e]; exact hs
  have hp : HasFPowerSeriesOnBall (fun _ : ℂ => (0 : ℂ)) p 0 r := by
    refine ⟨hrad, ENNReal.coe_pos.2 (NNReal.coe_pos.1 hρ), fun {t} ht => ?_⟩
    have ht' : ‖t‖ < ρ := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at ht
      exact_mod_cast ht
    have := h t ht'
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this
  have h0 := hp.hasFPowerSeriesAt.eq_zero_of_eventually (Eventually.of_forall fun _ => rfl)
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 h0

variable {n : ℕ}

/-- Total degree of a multi-index. -/
def mdeg (α : Fin n → ℕ) : ℕ := ∑ i, α i

/-- The multi-indices of total degree `k`. -/
def degSet (n k : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin (k + 1))).image fun β i => (β i : ℕ)).filter
    fun α => mdeg α = k

lemma mem_degSet {k : ℕ} {α : Fin n → ℕ} : α ∈ degSet n k ↔ mdeg α = k := by
  classical
  simp only [degSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine ⟨fun i => ⟨α i, ?_⟩, rfl⟩
  have : α i ≤ mdeg α := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma card_degSet_le (k : ℕ) : ((degSet n k).card : ℝ) ≤ (2 ^ n : ℝ) ^ k := by
  classical
  have h1 : (degSet n k).card ≤ (k + 1) ^ n := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
    simp
  have h2 : (k + 1) ^ n ≤ (2 ^ n) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) n
  exact_mod_cast h1.trans h2

lemma prod_pow_mdeg (t : ℂ) (y : Fin n → ℂ) (α : Fin n → ℕ) :
    ∏ i, (t * y i) ^ α i = t ^ mdeg α * ∏ i, y i ^ α i := by
  rw [mdeg, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow]
  exact Finset.prod_mul_distrib

lemma norm_prod_pow_le (y : Fin n → ℂ) (α : Fin n → ℕ) :
    ‖∏ i, y i ^ α i‖ ≤ ‖y‖ ^ mdeg α := by
  rw [norm_prod, mdeg, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) _

section growth

variable {F : (Fin n → ℂ) → ℂ} {C : ℝ} {N : ℕ}

/-- Coefficients of the degree-`k` part along `y`, at radius `R`. -/
def degCoeff (F : (Fin n → ℂ) → ℂ) (R : ℝ) (y : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ α ∈ degSet n k, cauchyCoeff F 0 (fun _ => R) α * ∏ i, y i ^ α i

variable (hc : Continuous F) (hs : SepHolOn F Set.univ) (hb : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ N)
include hc hs hb

omit hc hs in
lemma growth_C_nonneg : 0 ≤ C := by
  have := (norm_nonneg _).trans (hb 0)
  simpa using this

omit hc hs in
lemma norm_cauchyCoeff_growth {R : ℝ} (hR : 0 < R) (α : Fin n → ℕ) :
    ‖cauchyCoeff F 0 (fun _ => R) α‖ ≤ C * (1 + R) ^ N * (R ^ mdeg α)⁻¹ := by
  have hC := growth_C_nonneg hb
  have hM : ∀ ζ ∈ cpoly 0 (fun _ => R), ‖F ζ‖ ≤ C * (1 + R) ^ N := by
    intro ζ hζ
    have hζ' : ‖ζ‖ ≤ R := (pi_norm_le_iff_of_nonneg hR.le).2 fun i => by simpa using hζ i
    refine (hb ζ).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have := norm_cauchyCoeff_le F 0 (fun _ => hR) hM α
  rwa [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum] at this

lemma norm_degCoeff_le {R : ℝ} (hR : 0 < R) (y : Fin n → ℂ) (k : ℕ) :
    ‖degCoeff F R y k‖ ≤ C * (1 + R) ^ N * (2 ^ n * ‖y‖ / R) ^ k := by
  have hC := growth_C_nonneg hb
  have hterm : ∀ α ∈ degSet n k, ‖cauchyCoeff F 0 (fun _ => R) α * ∏ i, y i ^ α i‖ ≤
      C * (1 + R) ^ N * (‖y‖ / R) ^ k := by
    intro α hα
    rw [mem_degSet] at hα
    have h1 := norm_cauchyCoeff_growth hb hR α
    have h2 := norm_prod_pow_le y α
    rw [hα] at h1 h2
    rw [norm_mul]
    calc ‖cauchyCoeff F 0 (fun _ => R) α‖ * ‖∏ i, y i ^ α i‖
        ≤ (C * (1 + R) ^ N * (R ^ k)⁻¹) * ‖y‖ ^ k :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by positivity) (inv_nonneg.2 (by positivity)))
      _ = C * (1 + R) ^ N * (‖y‖ / R) ^ k := by rw [div_pow]; ring
  calc ‖degCoeff F R y k‖ ≤ ∑ α ∈ degSet n k, C * (1 + R) ^ N * (‖y‖ / R) ^ k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (degSet n k).card * (C * (1 + R) ^ N * (‖y‖ / R) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ n : ℝ) ^ k * (C * (1 + R) ^ N * (‖y‖ / R) ^ k) :=
        mul_le_mul_of_nonneg_right (card_degSet_le k) (by positivity)
    _ = C * (1 + R) ^ N * (2 ^ n * ‖y‖ / R) ^ k := by
        rw [mul_div_assoc, mul_pow]; ring

/-- **Expansion along a line, grouped by degree.** -/
lemma hasSum_degCoeff {R : ℝ} (hR : 0 < R) (y : Fin n → ℂ) {t : ℂ} (ht : ‖t‖ * ‖y‖ < R) :
    HasSum (fun k => degCoeff F R y k * t ^ k) (F (t • y)) := by
  classical
  have hy : t • y ∈ opoly 0 (fun _ => R) := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _)) ht
  have hexp := hasSum_cauchyCoeff F Set.univ isOpen_univ hc.continuousOn hs 0 (fun _ => R)
    (fun _ => hR) (subset_univ _) (t • y) hy
  have hfib := hexp.tsum_fiberwise mdeg
  refine (funext fun k => ?_ : (fun k => degCoeff F R y k * t ^ k) = _) ▸ hfib
  have hset : mdeg ⁻¹' {k} = ((degSet n k : Finset (Fin n → ℕ)) : Set (Fin n → ℕ)) := by
    ext α; simp [mem_degSet]
  rw [tsum_congr_set_coe (fun α => cauchyCoeff F 0 (fun _ => R) α *
    ∏ i, ((t • y) i - (0 : Fin n → ℂ) i) ^ α i) hset, Finset.tsum_subtype' (degSet n k)
    (fun α => cauchyCoeff F 0 (fun _ => R) α * ∏ i, ((t • y) i - (0 : Fin n → ℂ) i) ^ α i),
    degCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mem_degSet] at hα
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
  rw [prod_pow_mdeg, hα]; ring

/-- **The degree coefficients do not depend on the radius.** -/
lemma degCoeff_eq {R : ℝ} (hR : 0 < R) (y : Fin n → ℂ) : degCoeff F R y = degCoeff F 1 y := by
  have hC := growth_C_nonneg hb
  set s := ‖y‖
  set ρ : ℝ := min R 1 / (2 ^ (n + 1) * (s + 1))
  have hm : 0 < min R 1 := lt_min hR one_pos
  have hρ : 0 < ρ := by positivity
  have hρs : ∀ R' : ℝ, 0 < R' → min R 1 ≤ R' → 2 ^ n * s / R' * ρ ≤ 1 / 2 := by
    intro R' hR' hle
    simp only [ρ]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : s * min R 1 ≤ (s + 1) * R' :=
      mul_le_mul (by linarith) hle hm.le (by positivity)
    calc 2 ^ n * s * min R 1 * 2 = 2 ^ (n + 1) * (s * min R 1) := by ring
      _ ≤ 2 ^ (n + 1) * ((s + 1) * R') := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 * (R' * (2 ^ (n + 1) * (s + 1))) := by ring
  have hsub : degCoeff F R y - degCoeff F 1 y = 0 := by
    refine coeff_eq_zero_of_hasSum_zero hρ ?_ fun t ht => ?_
    · have hbd : ∀ k, ‖(degCoeff F R y - degCoeff F 1 y) k‖ * ρ ^ k ≤
          (C * (1 + R) ^ N + C * (1 + 1) ^ N) * (1 / 2) ^ k := by
        intro k
        rw [Pi.sub_apply, add_mul]
        refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
        rw [add_mul]
        refine add_le_add ?_ ?_
        · refine (mul_le_mul_of_nonneg_right (norm_degCoeff_le hc hs hb hR y k)
            (by positivity)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (hρs R hR (min_le_left _ _)) _) (by positivity)
        · refine (mul_le_mul_of_nonneg_right (norm_degCoeff_le hc hs hb one_pos y k)
            (by positivity)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (hρs 1 one_pos (min_le_right _ _)) _) (by positivity)
      exact Summable.of_nonneg_of_le (fun k => by positivity) hbd
        ((summable_geometric_two).mul_left _)
    · have hts : ‖t‖ * s < min R 1 := by
        have : ρ * s < min R 1 := by
          simp only [ρ]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ min R 1 * (s + 1))]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)) this
      have h1 := hasSum_degCoeff hc hs hb hR y (lt_of_lt_of_le hts (min_le_left _ _))
      have h2 := hasSum_degCoeff hc hs hb one_pos y (lt_of_lt_of_le hts (min_le_right _ _))
      have := h1.sub h2
      rw [sub_self] at this
      simpa [sub_mul] using this
  exact sub_eq_zero.1 hsub

/-- **The coefficients above the growth degree vanish.** -/
lemma degCoeff_eq_zero (y : Fin n → ℂ) {k : ℕ} (hk : N < k) : degCoeff F 1 y = degCoeff F 1 y ∧
    degCoeff F 1 y k = 0 := by
  refine ⟨rfl, ?_⟩
  have hC := growth_C_nonneg hb
  set q := 2 ^ n * ‖y‖
  set K := C * 2 ^ N * q ^ k
  have hbound : ∀ R : ℝ, 1 ≤ R → ‖degCoeff F 1 y k‖ ≤ K / R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    rw [← degCoeff_eq hc hs hb hR0 y]
    refine (norm_degCoeff_le hc hs hb hR0 y k).trans ?_
    have h1 : (1 + R) ^ N ≤ 2 ^ N * R ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : R ≤ R ^ (k - N) := le_self_pow₀ hR (by omega)
    have h3 : R ^ k = R ^ N * R ^ (k - N) := by rw [← pow_add]; congr 1; omega
    rw [div_pow, h3]
    have hRN : 0 < R ^ N := by positivity
    have hRk : 0 < R ^ (k - N) := by positivity
    have hq : 0 ≤ q ^ k := by positivity
    calc C * (1 + R) ^ N * (q ^ k / (R ^ N * R ^ (k - N)))
        ≤ C * (2 ^ N * R ^ N) * (q ^ k / (R ^ N * R ^ (k - N))) := by
          gcongr
      _ = C * 2 ^ N * q ^ k / R ^ (k - N) := by field_simp
      _ ≤ K / R := by
          simp only [K]
          exact div_le_div_of_nonneg_left (by positivity) hR0 h2
  have hlim : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have : ‖degCoeff F 1 y k‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun R hR => hbound R hR)
  exact norm_le_zero_iff.1 this

/-- **Liouville's theorem with polynomial growth.** -/
theorem eq_polynomial_of_growth :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, F z = MvPolynomial.eval z P := by
  classical
  refine ⟨∑ k ∈ Finset.range (N + 1), ∑ α ∈ degSet n k,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (cauchyCoeff F 0 (fun _ => 1) α), ?_⟩
  intro y
  set R : ℝ := ‖y‖ + 1
  have hR : 0 < R := by positivity
  have h1 := hasSum_degCoeff hc hs hb hR y (t := 1) (by simp [R])
  rw [degCoeff_eq hc hs hb hR y, one_smul] at h1
  have h2 : HasSum (fun k => degCoeff F 1 y k * (1 : ℂ) ^ k)
      (∑ k ∈ Finset.range (N + 1), degCoeff F 1 y k * (1 : ℂ) ^ k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [(degCoeff_eq_zero hc hs hb y (by omega)).2, zero_mul]
  rw [h1.unique h2, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, degCoeff, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

end growth

end SCV

end StableAdams.EtaleHomotopyType

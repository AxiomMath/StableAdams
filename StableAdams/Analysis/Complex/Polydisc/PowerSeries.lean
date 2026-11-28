module

public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Power series expansion on polydiscs

For `f` continuous and separately holomorphic on an open `U ⊇ cpoly a r` (positive radii), the
Cauchy coefficients

  `cauchyCoeff f a r α = (2πi)⁻ⁿ ∯_{T(a, r)} ∏ᵢ (ζᵢ - aᵢ)^{-(αᵢ+1)} f(ζ) dζ`

satisfy, for `y` in the open polydisc,

* `hasSum_cauchyCoeff`: `f y = ∑_α cauchyCoeff f a r α · ∏ᵢ (yᵢ - aᵢ)^{αᵢ}`;
* `norm_cauchyCoeff_le`: `‖cauchyCoeff f a r α‖ ≤ M ∏ᵢ rᵢ^{-αᵢ}`, where `M` bounds `‖f‖` on the torus.

The kernel `(∏ᵢ (ζᵢ - yᵢ))⁻¹` is expanded as a product of geometric series (`hasSum_prod_pi`), and the
sum is exchanged with the torus integral by dominated convergence.
-/

noncomputable section

open Complex Set MeasureTheory Function Filter Topology Metric
open scoped Real

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- **Products of absolutely summable series over `Fin n → ℕ`.** -/
theorem hasSum_prod_pi {n : ℕ} (g : Fin n → ℕ → ℂ) (s : Fin n → ℂ) (hg : ∀ i, HasSum (g i) (s i))
    (hn : ∀ i, Summable fun k => ‖g i k‖) :
    HasSum (fun α : Fin n → ℕ => ∏ i, g i (α i)) (∏ i, s i) ∧
      Summable (fun α : Fin n → ℕ => ‖∏ i, g i (α i)‖) := by
  induction n with
  | zero =>
    have : (fun α : Fin 0 → ℕ => ∏ i, g i (α i)) = fun _ => 1 := by
      funext α; exact Fin.prod_univ_zero _
    rw [this, Fin.prod_univ_zero]
    exact ⟨hasSum_unique _, (hasSum_unique _).summable⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => g (Fin.succ i)) (fun i => s (Fin.succ i))
      (fun i => hg (Fin.succ i)) (fun i => hn (Fin.succ i))
    have hsumN : Summable fun x : ℕ × (Fin n → ℕ) =>
        ‖g 0 x.1‖ * ‖∏ i : Fin n, g (Fin.succ i) (x.2 i)‖ :=
      summable_mul_of_summable_norm (f := fun k => ‖g 0 k‖)
        (g := fun β : Fin n → ℕ => ‖∏ i : Fin n, g (Fin.succ i) (β i)‖)
        (by simpa using hn 0) (by simpa using h2)
    have hsum : Summable fun x : ℕ × (Fin n → ℕ) => g 0 x.1 * ∏ i : Fin n, g (Fin.succ i) (x.2 i) :=
      Summable.of_norm (by simpa [norm_mul] using hsumN)
    have hmul := (hg 0).mul h1 hsum
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    have hcomp : (fun α : Fin (n + 1) → ℕ => ∏ i, g i (α i)) ∘ e =
        fun x : ℕ × (Fin n → ℕ) => g 0 x.1 * ∏ i : Fin n, g (Fin.succ i) (x.2 i) := by
      funext x
      simp only [comp_apply, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
    have hcompN : (fun α : Fin (n + 1) → ℕ => ‖∏ i, g i (α i)‖) ∘ e =
        fun x : ℕ × (Fin n → ℕ) => ‖g 0 x.1‖ * ‖∏ i : Fin n, g (Fin.succ i) (x.2 i)‖ := by
      funext x
      simp only [comp_apply, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, norm_mul]
    refine ⟨?_, ?_⟩
    · rw [← e.hasSum_iff, hcomp, Fin.prod_univ_succ]
      exact hmul
    · rw [← e.summable_iff, hcompN]
      exact hsumN

/-- The one-variable Cauchy kernel as a geometric series. -/
lemma hasSum_kernel1 {a y ζ : ℂ} (h : ‖y - a‖ < ‖ζ - a‖) :
    HasSum (fun k : ℕ => (y - a) ^ k * ((ζ - a) ^ (k + 1))⁻¹) (ζ - y)⁻¹ ∧
      Summable fun k : ℕ => ‖(y - a) ^ k * ((ζ - a) ^ (k + 1))⁻¹‖ := by
  have hζ : ζ - a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact (norm_nonneg _).not_gt h
  set q := (y - a) / (ζ - a)
  have hq : ‖q‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hζ)).2 h
  have hgeo := hasSum_geometric_of_norm_lt_one hq
  have hterm : ∀ k : ℕ, (y - a) ^ k * ((ζ - a) ^ (k + 1))⁻¹ = (ζ - a)⁻¹ * q ^ k := by
    intro k
    simp only [q, div_pow, pow_succ]
    field_simp
  have h1q : 1 - q ≠ 0 := by
    intro h0
    have : q = 1 := by linear_combination -h0
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  refine ⟨?_, ?_⟩
  · simp_rw [hterm]
    have : ζ - y = (ζ - a) * (1 - q) := by
      simp only [q]; field_simp; ring
    rw [this, mul_inv]
    exact hgeo.mul_left (ζ - a)⁻¹
  · simp_rw [hterm, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _

/-- The multi-variable Cauchy kernel as a product of geometric series. -/
lemma hasSum_kernel {n : ℕ} {a y ζ : Fin n → ℂ} (h : ∀ i, ‖y i - a i‖ < ‖ζ i - a i‖) :
    HasSum (fun α : Fin n → ℕ => ∏ i, ((y i - a i) ^ α i * ((ζ i - a i) ^ (α i + 1))⁻¹))
        (∏ i, (ζ i - y i))⁻¹ ∧
      Summable fun α : Fin n → ℕ => ‖∏ i, ((y i - a i) ^ α i * ((ζ i - a i) ^ (α i + 1))⁻¹)‖ := by
  have := hasSum_prod_pi (fun i k => (y i - a i) ^ k * ((ζ i - a i) ^ (k + 1))⁻¹)
    (fun i => (ζ i - y i)⁻¹) (fun i => (hasSum_kernel1 (h i)).1) (fun i => (hasSum_kernel1 (h i)).2)
  rwa [Finset.prod_inv_distrib] at this

lemma cpoly_eq_pi {n : ℕ} (a : Fin n → ℂ) (r : Fin n → ℝ) :
    cpoly a r = Set.univ.pi fun i => closedBall (a i) (r i) := by
  ext z; simp [cpoly, Set.mem_pi, dist_eq_norm]

lemma isCompact_cpoly {n : ℕ} (a : Fin n → ℂ) (r : Fin n → ℝ) : IsCompact (cpoly a r) := by
  rw [cpoly_eq_pi]; exact isCompact_univ_pi fun i => isCompact_closedBall _ _

/-- The Cauchy coefficients of `f` on the torus `T(a, r)`. -/
def cauchyCoeff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (a : Fin n → ℂ) (r : Fin n → ℝ) (α : Fin n → ℕ) : ℂ :=
  ((2 * π * I : ℂ) ^ n)⁻¹ • ∯ ζ in T(a, r), (∏ i, ((ζ i - a i) ^ (α i + 1))⁻¹) • f ζ

lemma norm_torusMap_sub {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (θ : Fin n → ℝ) (i : Fin n) : ‖torusMap a r θ i - a i‖ = r i := by
  simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (hr i)]

/-- **Cauchy estimates.** -/
theorem norm_cauchyCoeff_le {n : ℕ} (f : (Fin n → ℂ) → ℂ) (a : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) {M : ℝ} (hM : ∀ ζ ∈ cpoly a r, ‖f ζ‖ ≤ M) (α : Fin n → ℕ) :
    ‖cauchyCoeff f a r α‖ ≤ M * ∏ i, (r i ^ α i)⁻¹ := by
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hb : ∀ θ, ‖(∏ i, ((torusMap a r θ i - a i) ^ (α i + 1))⁻¹) • f (torusMap a r θ)‖ ≤
      (∏ i, (r i ^ (α i + 1))⁻¹) * M := by
    intro θ
    rw [norm_smul, norm_prod]
    simp_rw [norm_inv, norm_pow, norm_torusMap_sub a hr0 θ]
    exact mul_le_mul_of_nonneg_left (hM _ (torusMap_mem_cpoly a hr0 θ))
      (Finset.prod_nonneg fun i _ => inv_nonneg.2 (pow_nonneg (hr0 i) _))
  have hI := norm_torusIntegral_le_of_norm_le_const (c := a) (R := r)
    (f := fun ζ : Fin n → ℂ => (∏ i, ((ζ i - a i) ^ (α i + 1))⁻¹) • f ζ) hb
  unfold cauchyCoeff
  rw [norm_smul, norm_inv, norm_pow]
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [h2]
  have hpos : 0 < (2 * π) ^ n := pow_pos (by positivity) _
  calc ((2 * π) ^ n)⁻¹ * ‖∯ ζ in T(a, r), (∏ i, ((ζ i - a i) ^ (α i + 1))⁻¹) • f ζ‖
      ≤ ((2 * π) ^ n)⁻¹ * (((2 * π) ^ n * ∏ i, |r i|) * ((∏ i, (r i ^ (α i + 1))⁻¹) * M)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hpos.le)
    _ = M * ∏ i, (r i ^ α i)⁻¹ := by
        simp_rw [abs_of_pos (hr _)]
        have hPQ : (∏ i, r i) * ∏ i, (r i ^ (α i + 1))⁻¹ = ∏ i, (r i ^ α i)⁻¹ := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [pow_succ, mul_inv, mul_comm (r i ^ α i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hr i).ne',
            one_mul]
        calc ((2 * π) ^ n)⁻¹ * (((2 * π) ^ n * ∏ i, r i) * ((∏ i, (r i ^ (α i + 1))⁻¹) * M))
            = (((2 * π) ^ n)⁻¹ * (2 * π) ^ n) * ((∏ i, r i) * ∏ i, (r i ^ (α i + 1))⁻¹) * M := by
              ring
          _ = M * ∏ i, (r i ^ α i)⁻¹ := by rw [inv_mul_cancel₀ hpos.ne', hPQ]; ring

/-- **Power series expansion on polydiscs** of continuous separately holomorphic functions. -/
theorem hasSum_cauchyCoeff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (hc : ContinuousOn f U) (hs : SepHolOn f U) (a : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hsub : cpoly a r ⊆ U) (y : Fin n → ℂ) (hy : y ∈ opoly a r) :
    HasSum (fun α : Fin n → ℕ => cauchyCoeff f a r α * ∏ i, (y i - a i) ^ α i) (f y) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨M, hM⟩ := (isCompact_cpoly a r).exists_bound_of_continuousOn (hc.mono hsub)
  set K : (Fin n → ℕ) → (Fin n → ℂ) → ℂ := fun α ζ =>
    ∏ i, ((y i - a i) ^ α i * ((ζ i - a i) ^ (α i + 1))⁻¹)
  set B : (Fin n → ℕ) → ℝ := fun α => ∏ i, (‖y i - a i‖ ^ α i * (r i ^ (α i + 1))⁻¹)
  have hk : ∀ θ : Fin n → ℝ, HasSum (fun α => K α (torusMap a r θ)) (∏ i, (torusMap a r θ i - y i))⁻¹ ∧
      Summable fun α => ‖K α (torusMap a r θ)‖ := fun θ =>
    hasSum_kernel (fun i => by rw [norm_torusMap_sub a hr0 θ]; exact hy i)
  have hKn : ∀ α θ, ‖K α (torusMap a r θ)‖ = B α := by
    intro α θ
    simp only [K, B, norm_prod, norm_mul, norm_inv, norm_pow, norm_torusMap_sub a hr0 θ]
  have hBs : Summable B := by
    have := (hk 0).2
    simp_rw [hKn] at this
    exact this
  set J : (Fin n → ℝ) → ℂ := fun θ => ∏ i, (r i * exp (θ i * I) * I : ℂ)
  have hJn : ∀ θ, ‖J θ‖ = ∏ i, r i := by
    intro θ
    simp only [J, norm_prod, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, abs_of_nonneg (hr0 _)]
  have hJc : Continuous J := continuous_finsetProd _ fun i _ => by fun_prop
  have hfc : Continuous fun θ => f (torusMap a r θ) :=
    (hc.mono hsub).comp_continuous (by unfold torusMap; fun_prop) (torusMap_mem_cpoly a hr0)
  have hKc : ∀ α, Continuous fun θ => K α (torusMap a r θ) := by
    intro α
    refine continuous_finsetProd _ fun i _ => ?_
    refine continuous_const.mul (Continuous.inv₀ (by unfold torusMap; fun_prop) fun θ => ?_)
    refine pow_ne_zero _ fun h0 => ?_
    have := norm_torusMap_sub a hr0 θ i
    rw [h0, norm_zero] at this
    exact (hr i).ne' this.symm
  set F : (Fin n → ℕ) → (Fin n → ℝ) → ℂ := fun α θ =>
    J θ • (K α (torusMap a r θ) • f (torusMap a r θ))
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) fun _ => 2 * π)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hint := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : Fin n → ℝ) fun _ => 2 * π)) (F := F)
    (f := fun θ => J θ • ((∏ i, (torusMap a r θ i - y i))⁻¹ • f (torusMap a r θ)))
    (fun α _ => (∏ i, r i) * (B α * M))
    (fun α => (Continuous.aestronglyMeasurable (hJc.smul ((hKc α).smul hfc))))
    (fun α => Eventually.of_forall fun θ => by
      simp only [F, norm_smul, hJn, hKn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hM _ (torusMap_mem_cpoly a hr0 θ)) (by
          simp only [B]; exact Finset.prod_nonneg fun i _ =>
            mul_nonneg (pow_nonneg (norm_nonneg _) _) (inv_nonneg.2 (pow_nonneg (hr0 i) _))))
        (Finset.prod_nonneg fun i _ => hr0 i))
    (Eventually.of_forall fun θ => (hBs.mul_right M).mul_left _)
    (integrable_const _)
    (Eventually.of_forall fun θ => ((hk θ).1.smul_const _).const_smul _)
  -- identify the terms
  have hterm : ∀ α, (∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * π), F α θ) =
      (∏ i, (y i - a i) ^ α i) • ∯ ζ in T(a, r), (∏ i, ((ζ i - a i) ^ (α i + 1))⁻¹) • f ζ := by
    intro α
    rw [← torusIntegral_smul]
    unfold torusIntegral
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    have hK' : K α (torusMap a r θ) = (∏ i, (y i - a i) ^ α i) *
        ∏ i, ((torusMap a r θ i - a i) ^ (α i + 1))⁻¹ := Finset.prod_mul_distrib
    simp only [F, hK', smul_eq_mul, J]
    ring
  have hlim : (∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * π),
      J θ • ((∏ i, (torusMap a r θ i - y i))⁻¹ • f (torusMap a r θ))) =
      ∯ ζ in T(a, r), (∏ i, (ζ i - y i))⁻¹ • f ζ := rfl
  rw [hlim] at hint
  simp_rw [hterm] at hint
  have h2 := hint.const_smul ((2 * π * I : ℂ) ^ n)⁻¹
  rw [cauchy_polydisc f U hU hc hs a r hr hsub y hy] at h2
  have hfun : (fun α : Fin n → ℕ => cauchyCoeff f a r α * ∏ i, (y i - a i) ^ α i) =
      fun α => ((2 * π * I : ℂ) ^ n)⁻¹ • ((∏ i, (y i - a i) ^ α i) •
        ∯ ζ in T(a, r), (∏ i, ((ζ i - a i) ^ (α i + 1))⁻¹) • f ζ) := by
    funext α
    rw [cauchyCoeff, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfun]
  exact h2

end SCV

end StableAdams.EtaleHomotopyType

module

public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.HypersurfaceComplement
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.WeylLemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.PointwiseBound
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.SheetCutoff

@[expose] public section

/-!
# Moderate growth of square-integrable holomorphic functions on a covering of `{Δ ≠ 0}`

* `exists_poly_lip`: polynomials have polynomially bounded values and Lipschitz constants on
  unit balls.
* `moderate_of_holoX`: if `σ` is holomorphic on the sheets of `q : X → {Δ ≠ 0}` and lies in
  `L²(X, e^{-φ})` with `φ = phiW z₀ N`, then `|Δ(q x)|^b |σ x| ≤ C (1 + ‖q x‖)^a`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric Real
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma one_le_one_add_norm {E : Type*} [SeminormedAddCommGroup E] (z : E) : 1 ≤ 1 + ‖z‖ := by
  linarith [norm_nonneg z]

/-- **Polynomial growth and Lipschitz bounds for polynomials.** -/
lemma exists_poly_lip (p : MvPolynomial (Fin n) ℂ) :
    ∃ L : ℝ, ∃ D : ℕ, 0 ≤ L ∧ ∀ z w : Fin n → ℂ, ‖w - z‖ ≤ 1 →
      ‖MvPolynomial.eval z p‖ ≤ L * (1 + ‖z‖) ^ D ∧
      ‖MvPolynomial.eval w p - MvPolynomial.eval z p‖ ≤ L * (1 + ‖z‖) ^ D * ‖w - z‖ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, 0, norm_nonneg _, fun z w _ => ?_⟩
    simp only [MvPolynomial.eval_C, pow_zero, mul_one, sub_self, norm_zero, le_refl, true_and]
    positivity
  | add p r hp hr =>
    obtain ⟨L₁, D₁, hL₁, h₁⟩ := hp
    obtain ⟨L₂, D₂, hL₂, h₂⟩ := hr
    refine ⟨L₁ + L₂, max D₁ D₂, by positivity, fun z w hw => ?_⟩
    obtain ⟨a1, b1⟩ := h₁ z w hw
    obtain ⟨a2, b2⟩ := h₂ z w hw
    have hX := one_le_one_add_norm z
    have e1 : (1 + ‖z‖) ^ D₁ ≤ (1 + ‖z‖) ^ max D₁ D₂ := pow_le_pow_right₀ hX (le_max_left _ _)
    have e2 : (1 + ‖z‖) ^ D₂ ≤ (1 + ‖z‖) ^ max D₁ D₂ := pow_le_pow_right₀ hX (le_max_right _ _)
    have hw0 := norm_nonneg (w - z)
    have f1 : L₁ * (1 + ‖z‖) ^ D₁ ≤ L₁ * (1 + ‖z‖) ^ max D₁ D₂ := mul_le_mul_of_nonneg_left e1 hL₁
    have f2 : L₂ * (1 + ‖z‖) ^ D₂ ≤ L₂ * (1 + ‖z‖) ^ max D₁ D₂ := mul_le_mul_of_nonneg_left e2 hL₂
    have g1 := mul_le_mul_of_nonneg_right f1 hw0
    have g2 := mul_le_mul_of_nonneg_right f2 hw0
    simp only [map_add]
    constructor
    · calc ‖MvPolynomial.eval z p + MvPolynomial.eval z r‖
          ≤ ‖MvPolynomial.eval z p‖ + ‖MvPolynomial.eval z r‖ := norm_add_le _ _
        _ ≤ L₁ * (1 + ‖z‖) ^ D₁ + L₂ * (1 + ‖z‖) ^ D₂ := add_le_add a1 a2
        _ ≤ (L₁ + L₂) * (1 + ‖z‖) ^ max D₁ D₂ := by linarith
    · calc ‖MvPolynomial.eval w p + MvPolynomial.eval w r -
            (MvPolynomial.eval z p + MvPolynomial.eval z r)‖
          = ‖(MvPolynomial.eval w p - MvPolynomial.eval z p) +
              (MvPolynomial.eval w r - MvPolynomial.eval z r)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval w p - MvPolynomial.eval z p‖ +
              ‖MvPolynomial.eval w r - MvPolynomial.eval z r‖ := norm_add_le _ _
        _ ≤ L₁ * (1 + ‖z‖) ^ D₁ * ‖w - z‖ + L₂ * (1 + ‖z‖) ^ D₂ * ‖w - z‖ := add_le_add b1 b2
        _ ≤ (L₁ + L₂) * (1 + ‖z‖) ^ max D₁ D₂ * ‖w - z‖ := by linarith
  | mul_X p i hp =>
    obtain ⟨L, D, hL, h⟩ := hp
    refine ⟨2 * L, D + 1, by positivity, fun z w hw => ?_⟩
    obtain ⟨a1, b1⟩ := h z w hw
    have hzi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
    have hwi : ‖w i‖ ≤ ‖z‖ + 1 := by
      have : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
      have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        have := norm_add_le z (w - z); simpa using this
      linarith
    have hwzi : ‖w i - z i‖ ≤ ‖w - z‖ := by
      have := norm_le_pi_norm (w - z) i; simpa using this
    have hX := one_le_one_add_norm z
    have hPD : 0 ≤ L * (1 + ‖z‖) ^ D := by positivity
    have hw0 := norm_nonneg (w - z)
    simp only [map_mul, MvPolynomial.eval_X]
    constructor
    · rw [norm_mul]
      calc ‖MvPolynomial.eval z p‖ * ‖z i‖ ≤ L * (1 + ‖z‖) ^ D * (1 + ‖z‖) :=
            mul_le_mul a1 (by linarith) (norm_nonneg _) hPD
        _ ≤ 2 * L * (1 + ‖z‖) ^ (D + 1) := by rw [pow_succ]; nlinarith
    · have e : MvPolynomial.eval w p * w i - MvPolynomial.eval z p * z i =
          (MvPolynomial.eval w p - MvPolynomial.eval z p) * w i +
            MvPolynomial.eval z p * (w i - z i) := by ring
      rw [e]
      calc ‖(MvPolynomial.eval w p - MvPolynomial.eval z p) * w i +
            MvPolynomial.eval z p * (w i - z i)‖
          ≤ ‖MvPolynomial.eval w p - MvPolynomial.eval z p‖ * ‖w i‖ +
              ‖MvPolynomial.eval z p‖ * ‖w i - z i‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ L * (1 + ‖z‖) ^ D * ‖w - z‖ * (‖z‖ + 1) + L * (1 + ‖z‖) ^ D * ‖w - z‖ :=
            add_le_add (mul_le_mul b1 hwi (norm_nonneg _) (by positivity))
              (mul_le_mul a1 hwzi (norm_nonneg _) hPD)
        _ ≤ 2 * L * (1 + ‖z‖) ^ (D + 1) * ‖w - z‖ := by
            rw [pow_succ]
            have : 0 ≤ L * (1 + ‖z‖) ^ D * ‖w - z‖ := by positivity
            nlinarith

lemma rhoC_le_of_norm_le {c w : Fin n → ℂ} {K : ℝ} (hw : ‖w‖ ≤ K) :
    rhoC c w ≤ n * (K + ‖c‖) ^ 2 := by
  unfold rhoC
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖w j - c j‖ ^ 2 ≤ (K + ‖c‖) ^ 2 := by
    intro j _
    have h1 : ‖w j - c j‖ ≤ ‖w j‖ + ‖c j‖ := norm_sub_le _ _
    have h2 : ‖w j‖ ≤ K := (norm_le_pi_norm w j).trans hw
    have h3 : ‖c j‖ ≤ ‖c‖ := norm_le_pi_norm c j
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have := Finset.sum_le_card_nsmul _ _ _ h
  simpa using this

variable {Δ : MvPolynomial (Fin n) ℂ} {X : Type*} [TopologicalSpace X] [T2Space X]
  {q : X → UDelta Δ} (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q)

lemma one_add_mul_sq_le {m : ℝ} (hm : 0 ≤ m) {Y : ℝ} (hY : 1 ≤ Y) : 1 + m * Y ^ 2 ≤ (1 + m) * Y ^ 2 := by
  nlinarith [sq_nonneg Y]

set_option maxHeartbeats 3200000 in
include hq hfin in
/-- **Moderate growth of square-integrable holomorphic functions.** -/
theorem moderate_of_holoX (hne : (UDelta Δ).Nonempty) {σ : X → ℂ} (hσ : HoloX hq σ)
    {z₀ : Fin n → ℂ} {N : ℕ}
    (hL2 : MemLp σ 2 (wmeasX (isOpen_UDelta Δ) hq hsurj hne (phiW z₀ N))) :
    ∃ C : ℝ, ∃ a b : ℕ, ∀ x : X,
      ‖MvPolynomial.eval (q x : Fin n → ℂ) Δ‖ ^ b * ‖σ x‖ ≤ C * (1 + ‖(q x : Fin n → ℂ)‖) ^ a := by
  have hΩ := isOpen_UDelta Δ
  obtain ⟨L, D, hL0, hLip⟩ := exists_poly_lip Δ
  set E : ℝ := (eLpNorm σ 2 (wmeasX hΩ hq hsurj hne (phiW z₀ N))).toReal ^ 2
  have hE0 : 0 ≤ E := sq_nonneg _
  set c : ℝ := ‖z₀‖
  have hc0 : 0 ≤ c := norm_nonneg _
  set K₁ : ℝ := (16 * betaB * (3 * L + 2) ^ 2) ^ n
  set K₂ : ℝ := ((1 + n) * (2 + c) ^ 2) ^ (N + 1)
  have hβ := betaB_pos
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨Real.sqrt (K₁ * K₂ * E), n * D + (N + 1), n, fun x => ?_⟩
  set z : Fin n → ℂ := (q x : Fin n → ℂ)
  have hz : MvPolynomial.eval z Δ ≠ 0 := (q x).2
  set δ : ℝ := ‖MvPolynomial.eval z Δ‖
  have hδ : 0 < δ := norm_pos_iff.2 hz
  set X₀ : ℝ := 1 + ‖z‖
  have hX₀ : 1 ≤ X₀ := one_le_one_add_norm z
  have hXD : 1 ≤ X₀ ^ D := one_le_pow₀ hX₀
  set P : ℝ := L * X₀ ^ D
  have hP0 : 0 ≤ P := by positivity
  have hδP : δ ≤ P := (hLip z z (by simp)).1
  set r : ℝ := min 1 (δ / (2 * (P + 1)))
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrδ : r ≤ δ / (2 * (P + 1)) := min_le_right _ _
  -- the ball lies in `U`
  have hball : ball z r ⊆ UDelta Δ := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (hLip z w (hw.le.trans hr1)).2
    have h2 : P * ‖w - z‖ ≤ P * r := mul_le_mul_of_nonneg_left hw.le hP0
    have h3 : P * r ≤ δ / 2 := by
      calc P * r ≤ P * (δ / (2 * (P + 1))) := mul_le_mul_of_nonneg_left hrδ hP0
        _ ≤ δ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    show MvPolynomial.eval w Δ ≠ 0
    intro h0
    rw [h0, zero_sub, norm_neg] at h1
    change δ ≤ P * ‖w - z‖ at h1
    linarith
  -- the weight on the polydisc
  set T : ℝ := (1 + n * (‖z‖ + 1) ^ 2) * (1 + n * (‖z‖ + 1 + c) ^ 2) ^ N
  set ε : ℝ := r / 4
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by simp only [ε]; linarith
  have hεr : ε < r / 2 := by simp only [ε]; linarith
  have hS : ∀ w ∈ cpoly z (fun _ => ε), Real.exp (phiW z₀ N w) ≤ T := by
    intro w hw
    have hwz : ‖w - z‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun i => by simpa using hw i
    have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_add_le z (w - z)
      simp only [add_sub_cancel] at this
      linarith
    rw [exp_phiW]
    have h1 : rhoC 0 w ≤ n * (‖z‖ + 1) ^ 2 := by
      have := rhoC_le_of_norm_le (c := (0 : Fin n → ℂ)) hwn
      simpa using this
    have h2 : rhoC z₀ w ≤ n * (‖z‖ + 1 + c) ^ 2 := rhoC_le_of_norm_le hwn
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (one_add_rhoC_pos z₀ w).le (by linarith) N)
      (pow_nonneg (one_add_rhoC_pos z₀ w).le N) (by positivity)
  have hmain := ofReal_sq_norm_le hΩ hq hfin hsurj hne hσ x hε hεr
    (by linarith : r / 2 < r) hball (contDiff_phiW z₀ N).continuous.continuousOn hS
  have hfinE : eLpNorm σ 2 (wmeasX hΩ hq hsurj hne (phiW z₀ N)) ≠ ⊤ := hL2.ne
  have hT0 : 0 ≤ T := by positivity
  have hM0 : 0 ≤ ((ε ^ 2)⁻¹ * betaB) ^ n := by positivity
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top hfinE)) hmain
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at hR
  -- `δ ≤ M r`
  set M : ℝ := (3 * L + 2) * X₀ ^ D
  have hδM : δ ≤ M * r := by
    have h1 : δ ≤ M * 1 := by simp only [M, P] at hδP ⊢; nlinarith
    have h2 : δ ≤ M * (δ / (2 * (P + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : 2 * (P + 1) ≤ M := by simp only [M, P]; nlinarith
      nlinarith
    rcases min_choice 1 (δ / (2 * (P + 1))) with h | h
    · rw [show r = 1 from h]; exact h1
    · rw [show r = δ / (2 * (P + 1)) from h]; exact h2
  -- `δ^{2n} M_ε ≤ K₁ X₀^{2Dn}`
  have hMε : δ ^ (2 * n) * ((ε ^ 2)⁻¹ * betaB) ^ n ≤ K₁ * X₀ ^ (2 * (n * D)) := by
    have e1 : δ ^ (2 * n) * ((ε ^ 2)⁻¹ * betaB) ^ n = (16 * betaB * (δ / r) ^ 2) ^ n := by
      rw [pow_mul, ← mul_pow]
      congr 1
      simp only [ε]; field_simp; ring
    have e2 : (δ / r) ^ 2 ≤ ((3 * L + 2) * X₀ ^ D) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr0).2 hδM) 2
    rw [e1]
    calc (16 * betaB * (δ / r) ^ 2) ^ n ≤ (16 * betaB * ((3 * L + 2) * X₀ ^ D) ^ 2) ^ n :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left e2 (by positivity)) n
      _ = K₁ * X₀ ^ (2 * (n * D)) := by
          have e3 : 16 * betaB * ((3 * L + 2) * X₀ ^ D) ^ 2 =
              (16 * betaB * (3 * L + 2) ^ 2) * X₀ ^ (2 * D) := by ring
          rw [e3, mul_pow, ← pow_mul]
          congr 2
          ring
  -- `T ≤ K₂ X₀^{2(N+1)}`
  have hT : T ≤ K₂ * X₀ ^ (2 * (N + 1)) := by
    set Y : ℝ := (2 + c) * X₀
    have hY : 1 ≤ Y := by nlinarith
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have f1 : 1 + n * (‖z‖ + 1) ^ 2 ≤ (1 + n) * Y ^ 2 := by
      refine le_trans ?_ (one_add_mul_sq_le hn hY)
      have : ‖z‖ + 1 ≤ Y := by simp only [Y, X₀]; nlinarith [norm_nonneg z]
      nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ‖z‖ + 1) this 2]
    have f2 : 1 + n * (‖z‖ + 1 + c) ^ 2 ≤ (1 + n) * Y ^ 2 := by
      refine le_trans ?_ (one_add_mul_sq_le hn hY)
      have : ‖z‖ + 1 + c ≤ Y := by simp only [Y, X₀]; nlinarith [norm_nonneg z]
      nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ‖z‖ + 1 + c) this 2]
    calc T ≤ ((1 + n) * Y ^ 2) * ((1 + n) * Y ^ 2) ^ N :=
          mul_le_mul f1 (pow_le_pow_left₀ (by positivity) f2 N) (by positivity) (by positivity)
      _ = K₂ * X₀ ^ (2 * (N + 1)) := by
          have e3 : (1 + (n : ℝ)) * Y ^ 2 = ((1 + n) * (2 + c) ^ 2) * X₀ ^ 2 := by
            simp only [Y]; ring
          rw [e3, ← pow_succ', mul_pow, ← pow_mul]
  -- assemble
  have hsq : (δ ^ n * ‖σ x‖) ^ 2 ≤ K₁ * K₂ * E * X₀ ^ (2 * (n * D + (N + 1))) := by
    have e : (δ ^ n * ‖σ x‖) ^ 2 = δ ^ (2 * n) * ‖σ x‖ ^ 2 := by ring
    rw [e]
    calc δ ^ (2 * n) * ‖σ x‖ ^ 2 ≤ δ ^ (2 * n) * (((ε ^ 2)⁻¹ * betaB) ^ n * T * E) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (δ ^ (2 * n) * ((ε ^ 2)⁻¹ * betaB) ^ n) * T * E := by ring
      _ ≤ (K₁ * X₀ ^ (2 * (n * D))) * (K₂ * X₀ ^ (2 * (N + 1))) * E := by
          gcongr
      _ = K₁ * K₂ * E * X₀ ^ (2 * (n * D + (N + 1))) := by ring
  have hX0 : 0 ≤ X₀ ^ (n * D + (N + 1)) := by positivity
  have esq : (Real.sqrt (K₁ * K₂ * E) * X₀ ^ (n * D + (N + 1))) ^ 2 =
      K₁ * K₂ * E * X₀ ^ (2 * (n * D + (N + 1))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (n * D + (N + 1)) 2]
  have hsq' : (δ ^ n * ‖σ x‖) ^ 2 ≤ (Real.sqrt (K₁ * K₂ * E) * X₀ ^ (n * D + (N + 1))) ^ 2 := by
    rw [esq]; exact hsq
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq'

end RDom

end StableAdams.EtaleHomotopyType

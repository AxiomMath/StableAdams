module

public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LogNormSq
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormComp
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormNormSq

@[expose] public section

/-!
# Weights on a hypersurface complement `U = {Δ ≠ 0}`

* `sDelta Δ = |z|² + |1/Δ|²`: smooth on `U`, with Levi form `≥ |t|²` and compact sublevel sets in
  `U` (`isCompact_sDelta_sublevel`).
* `phiW z₀ λ = log (1 + |z|²) + λ log (1 + |z - z₀|²)` and `gamW = 2 log (1 + |z|²)`: for `λ ≥ 0`,
  `e^{-γ} |t|² ≤ Re ∑ φ_{jk̄} tⱼ t̄ₖ` (`hpos_phiW`).
-/

noncomputable section

open Set Filter Topology Real Function Metric
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma contDiff_mvEval (p : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ∞ fun z : Fin n → ℂ => MvPolynomial.eval z p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p r hp hr => simpa using hp.add hr
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ (fun _ => ℂ) i)

/-- The complement of the hypersurface. -/
def UDelta (Δ : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {z | MvPolynomial.eval z Δ ≠ 0}

lemma isOpen_UDelta (Δ : MvPolynomial (Fin n) ℂ) : IsOpen (UDelta Δ) :=
  isOpen_ne_fun (contDiff_mvEval Δ).continuous continuous_const

/-- `1 / Δ`. -/
def invDelta (Δ : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℂ := (MvPolynomial.eval z Δ)⁻¹

lemma contDiffOn_invDelta (Δ : MvPolynomial (Fin n) ℂ) :
    ContDiffOn ℂ ∞ (invDelta Δ) (UDelta Δ) :=
  (contDiff_mvEval Δ).contDiffOn.inv fun _ hz => hz

/-- The exhaustion `|z|² + |1/Δ|²`. -/
def sDelta (Δ : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  rhoC 0 z + ‖invDelta Δ z‖ ^ 2

lemma contDiffOn_normSq_invDelta (Δ : MvPolynomial (Fin n) ℂ) :
    ContDiffOn ℝ ∞ (fun z => ‖invDelta Δ z‖ ^ 2) (UDelta Δ) :=
  (contDiff_norm_sq ℝ).comp_contDiffOn ((contDiffOn_invDelta Δ).restrict_scalars ℝ)

lemma contDiffOn_sDelta (Δ : MvPolynomial (Fin n) ℂ) : ContDiffOn ℝ ∞ (sDelta Δ) (UDelta Δ) :=
  (contDiff_rhoC 0).contDiffOn.add (contDiffOn_normSq_invDelta Δ)

/-- **The exhaustion is strictly plurisubharmonic.** -/
lemma levi_sDelta (Δ : MvPolynomial (Fin n) ℂ) {z : Fin n → ℂ} (hz : z ∈ UDelta Δ)
    (t : Fin n → ℂ) :
    1 * ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ k, hessC (sDelta Δ) j k z * t j * conj (t k)).re := by
  have hU := isOpen_UDelta Δ
  have e : ∀ j k, hessC (sDelta Δ) j k z =
      hessC (rhoC 0) j k z + hessC (fun w => ‖invDelta Δ w‖ ^ 2) j k z := fun j k =>
    hessC_add hU (contDiff_rhoC 0).contDiffOn (contDiffOn_normSq_invDelta Δ) hz j k
  simp_rw [e, add_mul, Finset.sum_add_distrib, Complex.add_re, re_levi_rhoC]
  have h2 : 0 ≤ (∑ j, ∑ k, hessC (fun w => ‖invDelta Δ w‖ ^ 2) j k z * t j * conj (t k)).re := by
    simp_rw [hessC_normSq_holo hU (contDiffOn_invDelta Δ) hz]
    exact re_sum_dz_conj_nonneg _ t
  linarith

lemma sDelta_sublevel_eq (Δ : MvPolynomial (Fin n) ℂ) (t : ℝ) :
    {z | z ∈ UDelta Δ ∧ sDelta Δ z ≤ t} =
      {z | 1 ≤ ‖MvPolynomial.eval z Δ‖ ^ 2 * (t - rhoC 0 z)} := by
  ext z
  simp only [mem_ofPred_eq, UDelta, sDelta, invDelta, norm_inv, inv_pow]
  constructor
  · rintro ⟨hz, h⟩
    have hp : 0 < ‖MvPolynomial.eval z Δ‖ ^ 2 := by positivity
    have : (‖MvPolynomial.eval z Δ‖ ^ 2)⁻¹ ≤ t - rhoC 0 z := by linarith
    calc (1 : ℝ) = ‖MvPolynomial.eval z Δ‖ ^ 2 * (‖MvPolynomial.eval z Δ‖ ^ 2)⁻¹ := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp.le
  · intro h
    have hz : MvPolynomial.eval z Δ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; norm_num at h
    refine ⟨hz, ?_⟩
    have hp : 0 < ‖MvPolynomial.eval z Δ‖ ^ 2 := by positivity
    have : (‖MvPolynomial.eval z Δ‖ ^ 2)⁻¹ ≤ t - rhoC 0 z := by
      rw [inv_le_iff_one_le_mul₀ hp]; linarith
    linarith

/-- **The exhaustion has compact sublevel sets in `U`.** -/
lemma isCompact_sDelta_sublevel (Δ : MvPolynomial (Fin n) ℂ) (t : ℝ) :
    IsCompact {z | z ∈ UDelta Δ ∧ sDelta Δ z ≤ t} := by
  rw [sDelta_sublevel_eq]
  have hc : Continuous fun z : Fin n → ℂ => ‖MvPolynomial.eval z Δ‖ ^ 2 * (t - rhoC 0 z) :=
    ((contDiff_mvEval Δ).continuous.norm.pow 2).mul
      (continuous_const.sub (contDiff_rhoC 0).continuous)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const hc) ?_
  refine (isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := Real.sqrt |t|)).subset fun z hz => ?_
  simp only [mem_ofPred_eq] at hz
  have hlt : rhoC 0 z < t := by
    by_contra h
    rw [not_lt] at h
    have : ‖MvPolynomial.eval z Δ‖ ^ 2 * (t - rhoC 0 z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  rw [Real.le_sqrt (norm_nonneg _) (abs_nonneg _)]
  have h1 : ‖z j‖ ^ 2 ≤ rhoC 0 z := by
    unfold rhoC
    have := Finset.single_le_sum (f := fun l => ‖z l - (0 : Fin n → ℂ) l‖ ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    simpa using this
  linarith [le_abs_self t]

/-- `log (1 + |z|²) + λ log (1 + |z - z₀|²)`. -/
def phiW (z₀ : Fin n → ℂ) (lam : ℝ) (z : Fin n → ℂ) : ℝ :=
  logOne (rhoC 0 z) + lam * logOne (rhoC z₀ z)

/-- `2 log (1 + |z|²)`. -/
def gamW (z : Fin n → ℂ) : ℝ := 2 * logOne (rhoC 0 z)

lemma contDiff_logOne_rhoC (c : Fin n → ℂ) : ContDiff ℝ ∞ fun z => logOne (rhoC c z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h1 : rhoC c z ∈ Ioi (-1 : ℝ) := by
    have := rhoC_nonneg c z; simp only [mem_Ioi]; linarith
  exact (contDiffOn_logOne.contDiffAt (isOpen_Ioi.mem_nhds h1)).comp z
    ((contDiff_rhoC c).contDiffAt)

lemma contDiff_phiW (z₀ : Fin n → ℂ) (lam : ℝ) : ContDiff ℝ ∞ (phiW z₀ lam) :=
  (contDiff_logOne_rhoC 0).add (contDiff_const.mul (contDiff_logOne_rhoC z₀))

lemma continuous_gamW : Continuous (gamW (n := n)) :=
  continuous_const.mul (contDiff_logOne_rhoC 0).continuous

lemma hessC_const_mul {f : (Fin n → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (j k : Fin n)
    (z : Fin n → ℂ) : hessC (fun w => c * f w) j k z = (c : ℂ) * hessC f j k z := by
  have hχ : ContDiff ℝ ∞ fun t : ℝ => c * t := contDiff_const.mul contDiff_id
  have hd : deriv (fun t : ℝ => c * t) = fun _ => c := by
    funext t; simpa using ((hasDerivAt_id' t).const_mul c).deriv
  have h := hessC_comp isOpen_univ hχ hf.contDiffOn (mem_univ z) j k
  rw [hd] at h
  simpa using h

lemma exp_neg_gamW (z : Fin n → ℂ) : Real.exp (-gamW z) = ‖(1 + rhoC 0 z) ^ 2‖⁻¹ := by
  have hp : 0 < 1 + rhoC 0 z := by linarith [rhoC_nonneg 0 z]
  rw [gamW, logOne, norm_pow, Real.norm_of_nonneg hp.le,
    show (2 : ℝ) * Real.log (1 + rhoC 0 z) = Real.log ((1 + rhoC 0 z) ^ 2) by
      rw [Real.log_pow]; norm_num,
    Real.exp_neg, Real.exp_log (by positivity)]

/-- **Positivity of the base weight.** -/
lemma hpos_phiW (z₀ : Fin n → ℂ) {lam : ℝ} (hlam : 0 ≤ lam) (z t : Fin n → ℂ) :
    Real.exp (-gamW z) * ∑ j, ‖t j‖ ^ 2 ≤
      (∑ j, ∑ k, hessC (phiW z₀ lam) j k z * t j * conj (t k)).re := by
  have e : ∀ j k, hessC (phiW z₀ lam) j k z = hessC (fun w => logOne (rhoC 0 w)) j k z +
      (lam : ℂ) * hessC (fun w => logOne (rhoC z₀ w)) j k z := fun j k => by
    rw [← hessC_const_mul (contDiff_logOne_rhoC z₀)]
    exact hessC_add isOpen_univ (contDiff_logOne_rhoC 0).contDiffOn
      (contDiff_const.mul (contDiff_logOne_rhoC z₀)).contDiffOn (mem_univ z) j k
  simp_rw [e, add_mul, Finset.sum_add_distrib, Complex.add_re]
  have h2 : (∑ j, ∑ k, (lam : ℂ) * hessC (fun w => logOne (rhoC z₀ w)) j k z * t j *
      conj (t k)).re = lam * (∑ j, ∑ k, hessC (fun w => logOne (rhoC z₀ w)) j k z * t j *
        conj (t k)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h2, exp_neg_gamW]
  have h3 := re_levi_log_rho 0 z t
  have h4 := re_levi_log_rho z₀ z t
  have h5 : 0 ≤ ‖(1 + rhoC z₀ z) ^ 2‖⁻¹ * ∑ j, ‖t j‖ ^ 2 := by positivity
  nlinarith [mul_nonneg hlam (h5.trans h4)]

end RDom

end StableAdams.EtaleHomotopyType

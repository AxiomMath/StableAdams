module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Analysis.Complex.Wirtinger.Calculus
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormComp
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormNormSq
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Explicit weights

* `rhoC c z = ∑ⱼ |zⱼ - cⱼ|²`: `∂ⱼ ρ = conj (zⱼ - cⱼ)` and `ρ_{jk̄} = δⱼₖ`.
* `re_levi_log_rho`: `Re ∑ (log (1 + ρ))_{jk̄} tⱼ t̄ₖ ≥ |t|² / (1 + ρ)²`.
-/

noncomputable section

open Set Filter Topology Real Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

/-- `∑ⱼ |zⱼ - cⱼ|²`. -/
def rhoC (c : Fin n → ℂ) (z : Fin n → ℂ) : ℝ := ∑ j, ‖z j - c j‖ ^ 2

lemma rhoC_nonneg (c z : Fin n → ℂ) : 0 ≤ rhoC c z := by unfold rhoC; positivity

lemma contDiff_rhoC (c : Fin n → ℂ) : ContDiff ℝ ∞ (rhoC c) :=
  ContDiff.sum fun j _ => (contDiff_norm_sq ℝ).comp ((contDiff_apply ℝ (fun _ => ℂ) j).sub contDiff_const)

lemma hasFDerivAt_coord (c : Fin n → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    HasFDerivAt (fun w : Fin n → ℂ => w j - c j) (ContinuousLinearMap.proj (R := ℂ) j) z :=
  (hasFDerivAt_apply j z).sub_const (c j)

lemma dzJ_coord (c : Fin n → ℂ) (j k : Fin n) (z : Fin n → ℂ) :
    dzJ k (fun w => w j - c j) z = if j = k then 1 else 0 := by
  rw [dzJ_of_holo (hasFDerivAt_coord c j z).differentiableAt, (hasFDerivAt_coord c j z).fderiv]
  simp [Pi.single_apply]

lemma dzJ_phC_rhoC (c : Fin n → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    dzJ j (phC (rhoC c)) z = conj (z j - c j) := by
  classical
  have ephC : phC (rhoC c) = fun w => ∑ l, (w l - c l) * conj (w l - c l) := by
    funext w
    simp only [phC, rhoC, Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hd : ∀ l, DifferentiableAt ℝ (fun w : Fin n → ℂ => w l - c l) z := fun l =>
    (hasFDerivAt_coord c l z).differentiableAt.restrictScalars ℝ
  have hdc : ∀ l, DifferentiableAt ℝ (fun w : Fin n → ℂ => conj (w l - c l)) z := fun l =>
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp z (hd l)
  rw [ephC, dzJ_finset_sum (F := fun l w => (w l - c l) * conj (w l - c l)) Finset.univ j
    fun l _ => (hd l).mul (hdc l)]
  have hterm : ∀ l, dzJ j (fun w => (w l - c l) * conj (w l - c l)) z =
      (if l = j then 1 else 0) * conj (z l - c l) := fun l => by
    rw [dzJ_mul j (hd l) (hdc l), dzJ_coord c l j z,
      dzJ_conj_holo (hasFDerivAt_coord c l z).differentiableAt j, mul_zero, add_zero]
  simp_rw [hterm]
  simp

lemma hessC_rhoC (c : Fin n → ℂ) (j k : Fin n) (z : Fin n → ℂ) :
    hessC (rhoC c) j k z = if j = k then 1 else 0 := by
  have e : dzJ j (phC (rhoC c)) = fun w => conj (w j - c j) := funext (dzJ_phC_rhoC c j)
  simp only [hessC, e]
  rw [dbarJ_conj k ((hasFDerivAt_coord c j z).differentiableAt.restrictScalars ℝ),
    dzJ_coord c j k z]
  split_ifs <;> simp

lemma re_levi_rhoC (c : Fin n → ℂ) (z t : Fin n → ℂ) :
    (∑ j, ∑ k, hessC (rhoC c) j k z * t j * conj (t k)).re = ∑ j, ‖t j‖ ^ 2 := by
  classical
  simp only [hessC_rhoC]
  have e : ∀ j, ∑ k, (if j = k then (1 : ℂ) else 0) * t j * conj (t k) = t j * conj (t j) :=
    fun j => by simp
  simp_rw [e, Complex.mul_conj]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma sum_norm_dzJ_rhoC (c z : Fin n → ℂ) :
    ∑ j, ‖dzJ j (phC (rhoC c)) z‖ ^ 2 = rhoC c z := by
  simp only [dzJ_phC_rhoC, Complex.norm_conj, rhoC]

/-- `log (1 + t)`. -/
def logOne (t : ℝ) : ℝ := Real.log (1 + t)

lemma contDiffOn_logOne : ContDiffOn ℝ ∞ logOne (Ioi (-1)) := by
  refine Real.contDiffOn_log.comp (contDiff_const.add contDiff_id).contDiffOn fun t ht => ?_
  simp only [mem_compl_iff, mem_singleton_iff]
  have : (-1 : ℝ) < t := ht
  linarith

lemma hasDerivAt_logOne {t : ℝ} (ht : -1 < t) : HasDerivAt logOne (1 + t)⁻¹ t := by
  have h := ((hasDerivAt_id' t).const_add 1).log (by linarith)
  show HasDerivAt (fun y => Real.log (1 + y)) (1 + t)⁻¹ t
  simpa [one_div] using h

lemma deriv_logOne {t : ℝ} (ht : -1 < t) : deriv logOne t = (1 + t)⁻¹ :=
  (hasDerivAt_logOne ht).deriv

lemma deriv2_logOne {t : ℝ} (ht : -1 < t) : deriv (deriv logOne) t = -((1 + t) ^ 2)⁻¹ := by
  have he : deriv logOne =ᶠ[𝓝 t] fun s => (1 + s)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact deriv_logOne hs
  rw [he.deriv_eq]
  have h : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add 1).inv (by linarith)
  rw [h.deriv]
  ring

/-- **The Levi form of `log (1 + ρ)`.** -/
lemma re_levi_log_rho (c z t : Fin n → ℂ) :
    ‖(1 + rhoC c z) ^ 2‖⁻¹ * ∑ j, ‖t j‖ ^ 2 ≤
      (∑ j, ∑ k, hessC (fun w => logOne (rhoC c w)) j k z * t j * conj (t k)).re := by
  have hρ0 := rhoC_nonneg c z
  have hI : ∀ w ∈ (univ : Set (Fin n → ℂ)), rhoC c w ∈ Ioi (-1 : ℝ) := fun w _ => by
    have := rhoC_nonneg c w; simp only [mem_Ioi]; linarith
  have hH : ∀ j k, hessC (fun w => logOne (rhoC c w)) j k z =
      ((deriv (deriv logOne) (rhoC c z) : ℝ) : ℂ) * SCV.dbarJ k (phC (rhoC c)) z *
        dzJ j (phC (rhoC c)) z + ((deriv logOne (rhoC c z) : ℝ) : ℂ) * hessC (rhoC c) j k z :=
    fun j k => hessC_comp_on isOpen_univ isOpen_Ioi contDiffOn_logOne
      (contDiff_rhoC c).contDiffOn hI (mem_univ z) j k
  have hsd : DifferentiableAt ℝ (rhoC c) z := (contDiff_rhoC c).differentiable (by simp) z
  set a : Fin n → ℂ := fun j => dzJ j (phC (rhoC c)) z
  have hQ : ∑ j, ∑ k, SCV.dbarJ k (phC (rhoC c)) z * dzJ j (phC (rhoC c)) z * t j * conj (t k) =
      ∑ j, ∑ k, a j * conj (a k) * t j * conj (t k) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [dbarJ_phC_eq_conj hsd]; ring
  have e : ∑ j, ∑ k, hessC (fun w => logOne (rhoC c w)) j k z * t j * conj (t k) =
      ((deriv (deriv logOne) (rhoC c z) : ℝ) : ℂ) *
          (∑ j, ∑ k, a j * conj (a k) * t j * conj (t k)) +
        ((deriv logOne (rhoC c z) : ℝ) : ℂ) * ∑ j, ∑ k, hessC (rhoC c) j k z * t j * conj (t k) := by
    rw [← hQ]
    simp only [hH, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hρI : (-1 : ℝ) < rhoC c z := by linarith
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_levi_rhoC,
    deriv2_logOne hρI, deriv_logOne hρI]
  -- the rank-one term
  set Q := (∑ j, ∑ k, a j * conj (a k) * t j * conj (t k)).re
  have hQ0 : 0 ≤ Q := re_sum_dz_conj_nonneg a t
  have hQle : Q ≤ rhoC c z * ∑ j, ‖t j‖ ^ 2 := by
    have eQ : ∑ j, ∑ k, a j * conj (a k) * t j * conj (t k) =
        (∑ j, a j * t j) * conj (∑ k, a k * t k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]; ring
    have h1 : Q = ‖∑ j, a j * t j‖ ^ 2 := by
      simp only [Q, eQ, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : ‖∑ j, a j * t j‖ ≤ ∑ j, ‖a j‖ * ‖t j‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖a j‖) fun j => ‖t j‖
    have ha : ∑ j, ‖a j‖ ^ 2 = rhoC c z := sum_norm_dzJ_rhoC c z
    rw [ha] at h3
    have h4 : ‖∑ j, a j * t j‖ ≤ Real.sqrt (rhoC c z) * Real.sqrt (∑ j, ‖t j‖ ^ 2) := h2.trans h3
    rw [h1]
    calc ‖∑ j, a j * t j‖ ^ 2 ≤ (Real.sqrt (rhoC c z) * Real.sqrt (∑ j, ‖t j‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = rhoC c z * ∑ j, ‖t j‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hρ0, Real.sq_sqrt (by positivity)]
  have hp : 0 < 1 + rhoC c z := by linarith
  rw [norm_pow, Real.norm_of_nonneg hp.le]
  set T := ∑ j, ‖t j‖ ^ 2
  have hT : 0 ≤ T := by positivity
  rw [show (1 + rhoC c z)⁻¹ * T = ((1 + rhoC c z) ^ 2)⁻¹ * ((1 + rhoC c z) * T) by
    field_simp]
  have : ((1 + rhoC c z) ^ 2)⁻¹ * ((1 + rhoC c z) * T) - ((1 + rhoC c z) ^ 2)⁻¹ * Q ≥
      ((1 + rhoC c z) ^ 2)⁻¹ * T := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

end RDom

end StableAdams.EtaleHomotopyType

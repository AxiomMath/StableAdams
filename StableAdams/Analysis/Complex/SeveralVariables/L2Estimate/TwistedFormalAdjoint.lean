module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.FormalAdjoint
public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Wirtinger.Calculus

@[expose] public section

/-!
# The twisted formal adjoint

For weights `φ`, `ψ` on `ℂⁿ`, let `ϑ₁₂ = theta12 φ₁ φ₂` with `φ₁ = φ - 2ψ`, `φ₂ = φ - ψ`.

* `dzJ_congr`, `dzJ_of_notMem_tsupport`, `dbarJ_of_notMem_tsupport`, `dzJ_phC_eq`, `hessC_eq`: the
  derivatives of functions and weights are local;
* `dzJ_wt'`, `dzJ_phC_sub`: the derivatives of the weight `e^{-φ}` and of `φ - aψ`;
* `theta_eq_theta12`: `ϑ_φ f = e^{ψ} ϑ₁₂ f + ∑ ∂_jψ f_j` at points where the weights and `f` are
  differentiable;
* `norm_theta_sq_le`: the pointwise Cauchy–Schwarz bound
  `|ϑ_φ f|² ≤ 2 e^{2ψ} |ϑ₁₂ f|² + 2 |∂ψ|² |f|²`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

lemma dzJ_congr {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (h : F =ᶠ[𝓝 z] G) :
    dzJ j F z = dzJ j G z := by
  rw [dzJ, dzJ, h.fderiv_eq]

lemma dzJ_of_notMem_tsupport {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n)
    (hz : z ∉ tsupport F) : dzJ j F z = 0 := by
  rw [dzJ_congr j (notMem_tsupport_iff_eventuallyEq.1 hz), dzJ]; simp

lemma dbarJ_of_notMem_tsupport {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n)
    (hz : z ∉ tsupport F) : SCV.dbarJ j F z = 0 :=
  dbarJ_of_eventually_zero j (notMem_tsupport_iff_eventuallyEq.1 hz)

/-- Weights that agree on an open set have the same derivatives there. -/
lemma phC_eventuallyEq {φ φ' : (Fin n → ℂ) → ℝ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (h : ∀ z ∈ V, φ' z = φ z) {z : Fin n → ℂ} (hz : z ∈ V) : phC φ' =ᶠ[𝓝 z] phC φ := by
  filter_upwards [hV.mem_nhds hz] with w hw
  simp [phC, h w hw]

lemma dzJ_phC_eq {φ φ' : (Fin n → ℂ) → ℝ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (h : ∀ z ∈ V, φ' z = φ z) (j : Fin n) {z : Fin n → ℂ} (hz : z ∈ V) :
    dzJ j (phC φ') z = dzJ j (phC φ) z := dzJ_congr j (phC_eventuallyEq hV h hz)

lemma hessC_eq {φ φ' : (Fin n → ℂ) → ℝ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (h : ∀ z ∈ V, φ' z = φ z) (j k : Fin n) {z : Fin n → ℂ} (hz : z ∈ V) :
    hessC φ' j k z = hessC φ j k z := by
  refine dbarJ_congr k ?_
  filter_upwards [hV.mem_nhds hz] with w hw
  exact dzJ_phC_eq hV h j hw

lemma dzJ_wt' {φ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (hφd : DifferentiableAt ℝ φ z) (j : Fin n) :
    dzJ j (wt φ) z = -(wt φ z * dzJ j (phC φ) z) := by
  have hd : ∀ v, dirD v (wt φ) z = -(wt φ z * dirD v (phC φ) z) := by
    intro v
    have h1 : HasFDerivAt (wt φ) (Complex.ofRealCLM.comp
        (Real.exp (-φ z) • (-(fderiv ℝ φ z)))) z := by
      have := ((Real.hasDerivAt_exp (-φ z)).comp_hasFDerivAt z hφd.hasFDerivAt.neg)
      exact Complex.ofRealCLM.hasFDerivAt.comp z this
    have h2 : HasFDerivAt (phC φ) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hφd.hasFDerivAt
    simp only [dirD, h1.fderiv, h2.fderiv, wt]
    simp
  rw [dzJ_eq_dirD, dzJ_eq_dirD, hd, hd]
  ring

lemma dzJ_phC_sub {φ ψ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (a : ℝ) (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) (j : Fin n) :
    dzJ j (phC fun w => φ w - a * ψ w) z = dzJ j (phC φ) z - a * dzJ j (phC ψ) z := by
  have h1 : DifferentiableAt ℝ (phC φ) z := Complex.ofRealCLM.differentiableAt.comp z hφ
  have h2 : DifferentiableAt ℝ (phC ψ) z := Complex.ofRealCLM.differentiableAt.comp z hψ
  have e : phC (fun w => φ w - a * ψ w) = fun w => phC φ w - (a : ℂ) * phC ψ w := by
    funext w; simp [phC]
  rw [e, dzJ_eq_dirD, dzJ_eq_dirD, dzJ_eq_dirD, dirD_sub _ h1 (h2.const_mul _),
    dirD_sub _ h1 (h2.const_mul _), dirD_const_mul _ _ h2, dirD_const_mul _ _ h2]
  ring

/-- **`ϑ_φ f = e^{ψ} ϑ₁₂ f + ∑ ∂_jψ f_j`** at points where the weights are differentiable. -/
lemma theta_eq_theta12 {φ ψ : (Fin n → ℂ) → ℝ} {f : Fin n → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z)
    (hf : ∀ j, DifferentiableAt ℝ (f j) z) :
    theta φ f z = (Real.exp (ψ z) : ℂ) *
        theta12 (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f z +
      ∑ j, dzJ j (phC ψ) z * f j z := by
  have hφ₂ : DifferentiableAt ℝ (fun w => φ w - 1 * ψ w) z := hφ.sub (hψ.const_mul _)
  have hwd : DifferentiableAt ℝ (wt fun w => φ w - ψ w) z := by
    have : (fun w => φ w - ψ w) = fun w => φ w - 1 * ψ w := by funext w; ring
    rw [this]
    exact Complex.ofRealCLM.differentiableAt.comp z
      ((Real.differentiable_exp _).comp z hφ₂.neg)
  have hprod : ∀ j, dzJ j (fun w => wt (fun w => φ w - ψ w) w * f j w) z =
      wt (fun w => φ w - ψ w) z * (dzJ j (f j) z - (dzJ j (phC φ) z - dzJ j (phC ψ) z) * f j z) := by
    intro j
    rw [dzJ_mul j hwd (hf j)]
    have e1 : (fun w => φ w - ψ w) = fun w => φ w - 1 * ψ w := by funext w; ring
    have hd' : DifferentiableAt ℝ (fun w => φ w - ψ w) z := by rw [e1]; exact hφ₂
    rw [dzJ_wt' hd' j, e1, dzJ_phC_sub 1 hφ hψ j]
    push_cast
    ring
  simp only [theta, deltaJ, theta12, wtInv, hprod]
  have hexp : (Real.exp (ψ z) : ℂ) * (Real.exp (φ z - 2 * ψ z) : ℂ) *
      wt (fun w => φ w - ψ w) z = 1 := by
    simp only [wt]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    norm_num
    ring_nf
    simp
  have hS : ∑ i, (dzJ i (f i) z - (dzJ i (phC φ) z - dzJ i (phC ψ) z) * f i z) =
      ∑ i, (dzJ i (f i) z - dzJ i (phC φ) z * f i z) + ∑ i, dzJ i (phC ψ) z * f i z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← Finset.mul_sum, hS]
  linear_combination (∑ i, (dzJ i (f i) z - dzJ i (phC φ) z * f i z) +
    ∑ i, dzJ i (phC ψ) z * f i z) * hexp

/-- The pointwise Cauchy–Schwarz bound behind the twisted estimate. -/
lemma norm_theta_sq_le {φ ψ : (Fin n → ℂ) → ℝ} {f : Fin n → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z)
    (hf : ∀ j, DifferentiableAt ℝ (f j) z) :
    ‖theta φ f z‖ ^ 2 ≤ 2 * (Real.exp (ψ z) ^ 2 *
        ‖theta12 (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f z‖ ^ 2) +
      2 * ((∑ j, ‖dzJ j (phC ψ) z‖ ^ 2) * ∑ j, ‖f j z‖ ^ 2) := by
  rw [theta_eq_theta12 hφ hψ hf]
  set a := (Real.exp (ψ z) : ℂ) * theta12 (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f z
  set b := ∑ j, dzJ j (phC ψ) z * f j z
  have h1 : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
  have h2 : ‖a‖ ^ 2 = Real.exp (ψ z) ^ 2 *
      ‖theta12 (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f z‖ ^ 2 := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have h3 : ‖b‖ ^ 2 ≤ (∑ j, ‖dzJ j (phC ψ) z‖ ^ 2) * ∑ j, ‖f j z‖ ^ 2 := by
    have hb : ‖b‖ ≤ ∑ j, ‖dzJ j (phC ψ) z‖ * ‖f j z‖ :=
      (norm_sum_le _ _).trans (le_of_eq (by simp_rw [norm_mul]))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖dzJ j (phC ψ) z‖)
      (fun j => ‖f j z‖)
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
    nlinarith [hb, hcs, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (norm_nonneg (dzJ j (phC ψ) z)) (norm_nonneg (f j z))]
  rw [← h2]
  linarith

end L2

end StableAdams.EtaleHomotopyType

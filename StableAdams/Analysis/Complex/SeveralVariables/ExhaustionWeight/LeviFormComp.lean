module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedWeight
import StableAdams.Analysis.Complex.Wirtinger.Calculus
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# The Levi form of `χ ∘ s` and of sums

For real `s` and `f : ℝ → ℝ`:
* `dzJ_phC_comp`, `dbarJ_phC_comp`: `∂ⱼ(f∘s) = f'(s) ∂ⱼs` and `∂̄ⱼ(f∘s) = f'(s) ∂̄ⱼs`;
* `hessC_comp`: `(χ∘s)_{jk̄} = χ''(s) ∂̄ₖs ∂ⱼs + χ'(s) s_{jk̄}`;
* `re_levi_comp_ge`: for convex nondecreasing `χ`, the Levi form of `χ∘s` is at least
  `χ'(s)` times the Levi form of `s`;
* `hessC_add`: the Levi form is additive.
-/

open Set Filter Topology Real Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma fderiv_phC_comp {f : ℝ → ℝ} {s : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f (s z)) (hs : DifferentiableAt ℝ s z) :
    fderiv ℝ (phC fun w => f (s w)) z = deriv f (s z) • fderiv ℝ (phC s) z := by
  have h1 : HasFDerivAt (phC fun w => f (s w))
      (Complex.ofRealCLM.comp (deriv f (s z) • fderiv ℝ s z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hf.hasDerivAt.comp_hasFDerivAt z hs.hasFDerivAt)
  have h2 : HasFDerivAt (phC s) (Complex.ofRealCLM.comp (fderiv ℝ s z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hs.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  ext v
  simp [Complex.real_smul]

lemma differentiableAt_phC {s : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (hs : DifferentiableAt ℝ s z) :
    DifferentiableAt ℝ (phC s) z :=
  (Complex.ofRealCLM.differentiableAt).comp z hs

lemma dzJ_phC_comp {f : ℝ → ℝ} {s : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f (s z)) (hs : DifferentiableAt ℝ s z) (j : Fin n) :
    dzJ j (phC fun w => f (s w)) z = ((deriv f (s z) : ℝ) : ℂ) * dzJ j (phC s) z := by
  rw [dzJ_apply', dzJ_apply', fderiv_phC_comp hf hs]
  simp only [smul_apply, Complex.real_smul]
  ring

lemma dbarJ_phC_comp {f : ℝ → ℝ} {s : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f (s z)) (hs : DifferentiableAt ℝ s z) (j : Fin n) :
    SCV.dbarJ j (phC fun w => f (s w)) z = ((deriv f (s z) : ℝ) : ℂ) * SCV.dbarJ j (phC s) z := by
  have hd : DifferentiableAt ℝ (phC fun w => f (s w)) z :=
    differentiableAt_phC (hf.comp z hs)
  rw [dbarJ_apply' j hd, dbarJ_apply' j (differentiableAt_phC hs), fderiv_phC_comp hf hs]
  simp only [smul_apply, Complex.real_smul]
  ring

/-- For real `s`, `∂̄ⱼ s = conj (∂ⱼ s)`. -/
lemma dbarJ_phC_eq_conj {s : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (hs : DifferentiableAt ℝ s z)
    (j : Fin n) : SCV.dbarJ j (phC s) z = conj (dzJ j (phC s) z) := by
  have h := dbarJ_conj j (differentiableAt_phC hs)
  have e : (fun w => conj (phC s w)) = phC s := by
    funext w; simp [phC]
  rw [e] at h
  exact h

variable {U : Set (Fin n → ℂ)} (hU : IsOpen U)

include hU in
/-- **The Levi form of `χ ∘ s`.** -/
lemma hessC_comp {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {s : (Fin n → ℂ) → ℝ}
    (hs : ContDiffOn ℝ ∞ s U) {z : Fin n → ℂ} (hz : z ∈ U) (j k : Fin n) :
    hessC (fun w => χ (s w)) j k z =
      ((deriv (deriv χ) (s z) : ℝ) : ℂ) * SCV.dbarJ k (phC s) z * dzJ j (phC s) z +
        ((deriv χ (s z) : ℝ) : ℂ) * hessC s j k z := by
  have hsd : ∀ w ∈ U, DifferentiableAt ℝ s w := fun w hw =>
    (hs.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have hχ'd : Differentiable ℝ (deriv χ) := hχ'.differentiable (by simp)
  have hphC : ContDiffOn ℝ ∞ (phC s) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  have hdz : ContDiffOn ℝ ∞ (dzJ j (phC s)) U := contDiffOn_dzJ' hU hphC j
  -- first derivatives near z
  have e1 : dzJ j (phC fun w => χ (s w)) =ᶠ[𝓝 z]
      fun w => phC (fun w => deriv χ (s w)) w * dzJ j (phC s) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [dzJ_phC_comp (hχd _) (hsd w hw)]
    rfl
  simp only [hessC]
  rw [dbarJ_congr k e1, dbarJ_mul k (differentiableAt_phC (s := fun w => deriv χ (s w)) ((hχ'd _).comp z (hsd z hz)))
    ((hdz.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),
    dbarJ_phC_comp (hχ'd _) (hsd z hz)]
  simp only [phC]

/-- The rank-one term is a nonnegative real. -/
lemma re_sum_dbar_dz_nonneg {s : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (hs : DifferentiableAt ℝ s z)
    (t : Fin n → ℂ) :
    0 ≤ (∑ j, ∑ k, SCV.dbarJ k (phC s) z * dzJ j (phC s) z * t j * conj (t k)).re := by
  have e : ∑ j, ∑ k, SCV.dbarJ k (phC s) z * dzJ j (phC s) z * t j * conj (t k) =
      (∑ j, dzJ j (phC s) z * t j) * conj (∑ k, dzJ k (phC s) z * t k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dbarJ_phC_eq_conj hs, map_mul]
    ring
  rw [e, Complex.mul_conj]
  exact Complex.normSq_nonneg _

include hU in
/-- **The Levi form of a convex nondecreasing function of `s`.** -/
lemma re_levi_comp_ge {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ2 : ∀ t, 0 ≤ deriv (deriv χ) t)
    {s : (Fin n → ℂ) → ℝ} (hs : ContDiffOn ℝ ∞ s U) {z : Fin n → ℂ} (hz : z ∈ U)
    (t : Fin n → ℂ) :
    deriv χ (s z) * (∑ j, ∑ k, hessC s j k z * t j * conj (t k)).re ≤
      (∑ j, ∑ k, hessC (fun w => χ (s w)) j k z * t j * conj (t k)).re := by
  have hsd : DifferentiableAt ℝ s z := (hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  simp_rw [hessC_comp hU hχ hs hz]
  have e : ∑ j, ∑ k, (((deriv (deriv χ) (s z) : ℝ) : ℂ) * SCV.dbarJ k (phC s) z * dzJ j (phC s) z +
      ((deriv χ (s z) : ℝ) : ℂ) * hessC s j k z) * t j * conj (t k) =
      ((deriv (deriv χ) (s z) : ℝ) : ℂ) *
        (∑ j, ∑ k, SCV.dbarJ k (phC s) z * dzJ j (phC s) z * t j * conj (t k)) +
      ((deriv χ (s z) : ℝ) : ℂ) * ∑ j, ∑ k, hessC s j k z * t j * conj (t k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have := mul_nonneg (hχ2 (s z)) (re_sum_dbar_dz_nonneg hsd t)
  linarith

include hU in
/-- **The Levi form is additive.** -/
lemma hessC_add {φ ψ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {z : Fin n → ℂ} (hz : z ∈ U) (j k : Fin n) :
    hessC (fun w => φ w + ψ w) j k z = hessC φ j k z + hessC ψ j k z := by
  have hφC : ContDiffOn ℝ ∞ (phC φ) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  have hψC : ContDiffOn ℝ ∞ (phC ψ) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hψ
  have e1 : dzJ j (phC fun w => φ w + ψ w) =ᶠ[𝓝 z] fun w => dzJ j (phC φ) w + dzJ j (phC ψ) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have : phC (fun w => φ w + ψ w) = fun w => phC φ w + phC ψ w := by
      funext w; simp [phC]
    rw [this, dzJ_add' j ((hφC.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
      ((hψC.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))]
  simp only [hessC]
  rw [dbarJ_congr k e1, dbarJ_add k
    (((contDiffOn_dzJ' hU hφC j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    (((contDiffOn_dzJ' hU hψC j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]

end RDom

end StableAdams.EtaleHomotopyType

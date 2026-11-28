module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Pompeiu.DbarEquationDisc
import StableAdams.Analysis.Complex.Wirtinger.Calculus
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormComp
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Levi forms of the weights on hypersurface complements

* `dbarJ_of_holo`, `dzJ_of_holo`: for `F` holomorphic, `∂̄ⱼF = 0` and `∂ⱼF = F'(eⱼ)`.
* `hessC_normSq_holo`: for `F` holomorphic, `(|F|²)_{jk̄} = ∂ⱼF · conj (∂ₖF)`.
* `hessC_comp_on`: the chain rule for `χ ∘ s` with `χ` smooth on an open interval containing the
  values of `s`.
-/

noncomputable section

open Set Filter Topology Real Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma dbarJ_of_holo {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hF : DifferentiableAt ℂ F z)
    (j : Fin n) : SCV.dbarJ j F z = 0 := by
  have hu : DifferentiableAt ℂ (fun t : ℂ => update z j t) (z j) :=
    (hasFDerivAt_update (𝕜 := ℂ) z (z j)).differentiableAt
  have hF' : DifferentiableAt ℂ F (update z j (z j)) := by rw [update_eq_self]; exact hF
  exact Artin.dbar_eq_zero_of_differentiableAt (hF'.comp (z j) hu)

lemma dzJ_of_holo {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hF : DifferentiableAt ℂ F z)
    (j : Fin n) : dzJ j F z = fderiv ℂ F z (Pi.single j 1) := by
  rw [dzJ_apply', hF.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have e : (Pi.single j Complex.I : Fin n → ℂ) = Complex.I • Pi.single j 1 := by
    rw [← Pi.single_smul]; simp
  rw [e, map_smul, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma dzJ_conj_holo {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hF : DifferentiableAt ℂ F z)
    (j : Fin n) : dzJ j (fun w => conj (F w)) z = 0 := by
  rw [dzJ_conj j (hF.restrictScalars ℝ), dbarJ_of_holo hF j, map_zero]

variable {U : Set (Fin n → ℂ)} (hU : IsOpen U)

include hU in
lemma differentiableOn_dzJ_holo {F : (Fin n → ℂ) → ℂ} (hF : ContDiffOn ℂ ∞ F U) (j : Fin n) :
    ∀ z ∈ U, (dzJ j F =ᶠ[𝓝 z] fun w => fderiv ℂ F w (Pi.single j 1)) ∧
      DifferentiableAt ℂ (fun w => fderiv ℂ F w (Pi.single j 1)) z := by
  intro z hz
  refine ⟨?_, ?_⟩
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact dzJ_of_holo ((hF.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)) j
  · have h1 : ContDiffOn ℂ ∞ (fderiv ℂ F) U := hF.fderiv_of_isOpen hU (by simp)
    have := (h1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).differentiableAt.comp z this

include hU in
/-- **The Levi form of `|F|²` for holomorphic `F`.** -/
lemma hessC_normSq_holo {F : (Fin n → ℂ) → ℂ} (hF : ContDiffOn ℂ ∞ F U) {z : Fin n → ℂ}
    (hz : z ∈ U) (j k : Fin n) :
    hessC (fun w => ‖F w‖ ^ 2) j k z = dzJ j F z * conj (dzJ k F z) := by
  have hFd : ∀ w ∈ U, DifferentiableAt ℂ F w := fun w hw =>
    (hF.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hFr : ∀ w ∈ U, DifferentiableAt ℝ F w := fun w hw => (hFd w hw).restrictScalars ℝ
  have hFc : ∀ w ∈ U, DifferentiableAt ℝ (fun w => conj (F w)) w := fun w hw =>
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp w (hFr w hw)
  have ephC : phC (fun w => ‖F w‖ ^ 2) = fun w => F w * conj (F w) := by
    funext w
    simp only [phC, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have e1 : dzJ j (phC fun w => ‖F w‖ ^ 2) =ᶠ[𝓝 z] fun w => dzJ j F w * conj (F w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [ephC, dzJ_mul j (hFr w hw) (hFc w hw),
      dzJ_conj_holo (hFd w hw) j, mul_zero, add_zero]
  obtain ⟨hev, hdiff⟩ := differentiableOn_dzJ_holo hU hF j z hz
  have hdz : DifferentiableAt ℝ (dzJ j F) z :=
    (hdiff.restrictScalars ℝ).congr_of_eventuallyEq hev
  simp only [hessC]
  rw [dbarJ_congr k e1, dbarJ_mul k hdz (hFc z hz), dbarJ_conj k (hFr z hz),
    dbarJ_congr k hev, dbarJ_of_holo hdiff k, zero_mul, zero_add]

/-- The rank-one Levi forms are nonnegative. -/
lemma re_sum_dz_conj_nonneg (a : Fin n → ℂ) (t : Fin n → ℂ) :
    0 ≤ (∑ j, ∑ k, a j * conj (a k) * t j * conj (t k)).re := by
  have e : ∑ j, ∑ k, a j * conj (a k) * t j * conj (t k) =
      (∑ j, a j * t j) * conj (∑ k, a k * t k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; ring
  rw [e, Complex.mul_conj]
  exact Complex.normSq_nonneg _

include hU in
/-- **The chain rule for the Levi form**, `χ` smooth on an open interval. -/
lemma hessC_comp_on {χ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hχ : ContDiffOn ℝ ∞ χ I)
    {s : (Fin n → ℂ) → ℝ} (hs : ContDiffOn ℝ ∞ s U) (hsI : ∀ w ∈ U, s w ∈ I) {z : Fin n → ℂ}
    (hz : z ∈ U) (j k : Fin n) :
    hessC (fun w => χ (s w)) j k z =
      ((deriv (deriv χ) (s z) : ℝ) : ℂ) * SCV.dbarJ k (phC s) z * dzJ j (phC s) z +
        ((deriv χ (s z) : ℝ) : ℂ) * hessC s j k z := by
  have hsd : ∀ w ∈ U, DifferentiableAt ℝ s w := fun w hw =>
    (hs.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hχd : ∀ w ∈ U, DifferentiableAt ℝ χ (s w) := fun w hw =>
    (hχ.contDiffAt (hI.mem_nhds (hsI w hw))).differentiableAt (by simp)
  have hχ' : ContDiffOn ℝ ∞ (deriv χ) I := hχ.deriv_of_isOpen hI (by simp)
  have hχ'd : DifferentiableAt ℝ (deriv χ) (s z) :=
    (hχ'.contDiffAt (hI.mem_nhds (hsI z hz))).differentiableAt (by simp)
  have hphC : ContDiffOn ℝ ∞ (phC s) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  have hdz : ContDiffOn ℝ ∞ (dzJ j (phC s)) U := contDiffOn_dzJ' hU hphC j
  have e1 : dzJ j (phC fun w => χ (s w)) =ᶠ[𝓝 z]
      fun w => phC (fun w => deriv χ (s w)) w * dzJ j (phC s) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [dzJ_phC_comp (hχd w hw) (hsd w hw)]
    rfl
  simp only [hessC]
  rw [dbarJ_congr k e1, dbarJ_mul k
    (differentiableAt_phC (s := fun w => deriv χ (s w)) (hχ'd.comp z (hsd z hz)))
    ((hdz.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),
    dbarJ_phC_comp hχ'd (hsd z hz)]
  simp only [phC]

end RDom

end StableAdams.EtaleHomotopyType

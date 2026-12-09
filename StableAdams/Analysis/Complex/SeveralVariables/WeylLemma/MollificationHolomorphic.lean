module

public import StableAdams.Analysis.Complex.Pompeiu.CoordinateDbar
public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.ProductMollifier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Wirtinger.CauchyRiemann
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# Mollifications of weakly holomorphic functions are holomorphic

`u` is *weakly holomorphic* on an open `Ω ⊆ ℂⁿ` (`WeakHol Ω u`) if it is locally integrable on `Ω`
and `∫ u · ∂φ/∂z̄_j = 0` for every smooth `φ` compactly supported in `Ω` and every `j`.

* `moll ε u z = ∫ u(t) molN ε (z - t) dt`, the mollification by the product mollifier.
* **`moll_holo`**: if `cpoly z₀ (4r) ⊆ Ω` and `0 < ε ≤ r`, then `moll ε u` is smooth and holomorphic
  on the ball of radius `2r` about `z₀`. Differentiating under the integral gives
  `∂(moll ε u)/∂z̄_j (z) = -∫ u · ∂φ/∂z̄_j` with `φ(t) = molN ε (z - t)`, which vanishes by weak
  holomorphy.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff Convolution

namespace StableAdams.EtaleHomotopyType

namespace SCV

open Artin (dbarCLM mulL)

variable {n : ℕ}

/-- The mollifier, as a complex function. -/
def molC (ε : ℝ) (w : Fin n → ℂ) : ℂ := (molN ε w : ℂ)

lemma contDiff_molC (ε : ℝ) : ContDiff ℝ ∞ (molC (n := n) ε) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_molN ε)

lemma hasCompactSupport_molC {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (molC (n := n) ε) :=
  (hasCompactSupport_molN hε).comp_left Complex.ofReal_zero

lemma molC_eq_zero_of_notMem {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℂ}
    (hw : w ∉ cpoly 0 (fun _ => ε)) : molC ε w = 0 := by
  simp only [cpoly, mem_ofPred_eq, Pi.zero_apply, sub_zero, not_forall, not_le] at hw
  obtain ⟨i, hi⟩ := hw
  simp [molC, molN_eq_zero hε ⟨i, hi.le⟩]

lemma molC_eventually_zero {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℂ}
    (hw : w ∉ cpoly 0 (fun _ => ε)) : molC ε =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [(isCompact_cpoly 0 (fun _ => ε)).isClosed.isOpen_compl.mem_nhds hw] with v hv
  exact molC_eq_zero_of_notMem hε hv

/-- Weak holomorphy on an open set. -/
def WeakHol (Ω : Set (Fin n → ℂ)) (u : (Fin n → ℂ) → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∀ (j : Fin n) (φ : (Fin n → ℂ) → ℂ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ z, u z * dbarJ j φ z = 0

/-- The mollification. -/
def moll (ε : ℝ) (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ := ∫ t, u t * molC ε (z - t)

lemma mem_cpoly_sub {ε : ℝ} {z t : Fin n → ℂ} :
    z - t ∈ cpoly 0 (fun _ => ε) ↔ t ∈ cpoly z (fun _ => ε) := by
  simp [cpoly, norm_sub_rev]

lemma moll_eq_conv {K : Set (Fin n → ℂ)} (u : (Fin n → ℂ) → ℂ) {ε : ℝ} (hε : 0 < ε)
    {z : Fin n → ℂ} (hK : cpoly z (fun _ => ε) ⊆ K) :
    moll ε u z = (K.indicator u ⋆[mulL, volume] molC ε) z := by
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [mulL, ContinuousLinearMap.mul_apply']
  by_cases ht : t ∈ K
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht, zero_mul]
    have : z - t ∉ cpoly 0 (fun _ => ε) := fun h => ht (hK (mem_cpoly_sub.1 h))
    rw [molC_eq_zero_of_notMem hε this, mul_zero]

/-- `∂̄` of a convolution with the mollifier. -/
lemma dbarJ_conv {f : (Fin n → ℂ) → ℂ} (hf : LocallyIntegrable f) {ε : ℝ} (hε : 0 < ε)
    (j : Fin n) (z : Fin n → ℂ) :
    dbarJ j (f ⋆[mulL, volume] molC ε) z = ∫ t, f t * dbarJ j (molC ε) (z - t) := by
  have hcg := hasCompactSupport_molC (n := n) hε
  have hg1 : ContDiff ℝ 1 (molC (n := n) ε) := (contDiff_molC ε).of_le (by simp)
  have hD := hcg.hasFDerivAt_convolution_right mulL hf hg1 z
  have hcd : HasCompactSupport (fderiv ℝ (molC (n := n) ε)) := hcg.fderiv ℝ
  have hcc : Continuous (fderiv ℝ (molC (n := n) ε)) := (contDiff_molC ε).continuous_fderiv (by simp)
  rw [dbarJ_eq_of_differentiableAt j hD.differentiableAt, hD.fderiv, Artin.dbarCLM_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [convolution_precompR_apply (L := mulL) hf hcd hcc,
    convolution_precompR_apply (L := mulL) hf hcd hcc,
    convolution_def, convolution_def]
  have hint : ∀ v : Fin n → ℂ,
      Integrable fun t => mulL (f t) (fderiv ℝ (molC ε) (z - t) v) := by
    intro v
    have hs2 : HasCompactSupport fun a => fderiv ℝ (molC (n := n) ε) a v :=
      hcd.comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)
    have hc2 : Continuous fun a => fderiv ℝ (molC (n := n) ε) a v :=
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp hcc
    exact hs2.convolutionExists_right mulL hf hc2 z
  rw [← integral_const_mul, ← integral_add (hint _) ((hint _).const_mul Complex.I),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [dbarJ_eq_of_differentiableAt j ((contDiff_molC (n := n) ε).differentiable (by simp) (z - t)),
    Artin.dbarCLM_apply]
  simp only [mulL, ContinuousLinearMap.mul_apply', ContinuousLinearMap.comp_apply]
  ring

/-- `∂̄` of the reflected mollifier. -/
lemma dbarJ_reflect (ε : ℝ) (j : Fin n) (z t : Fin n → ℂ) :
    dbarJ j (fun s => molC ε (z - s)) t = -dbarJ j (molC ε) (z - t) := by
  have hdg := (contDiff_molC (n := n) ε).differentiable (by simp) (z - t)
  have hd : HasFDerivAt (fun s => molC ε (z - s)) (-(fderiv ℝ (molC ε) (z - t))) t := by
    have h1 := hdg.hasFDerivAt.comp t ((hasFDerivAt_const z t).sub (hasFDerivAt_id t))
    refine h1.congr_fderiv ?_
    ext v; simp
  rw [dbarJ_eq_of_differentiableAt j hd.differentiableAt, hd.fderiv,
    dbarJ_eq_of_differentiableAt j hdg, ContinuousLinearMap.neg_comp, map_neg]

/-- **Mollifications of weakly holomorphic functions are holomorphic.** -/
theorem moll_holo {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℂ) → ℂ} (hu : WeakHol Ω u)
    {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hK : cpoly z₀ (fun _ => 4 * r) ⊆ Ω) {ε : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r) :
    ContDiffOn ℝ ∞ (moll ε u) (ball z₀ (2 * r)) ∧ DifferentiableOn ℂ (moll ε u) (ball z₀ (2 * r)) := by
  classical
  set K := cpoly z₀ (fun _ => 4 * r)
  have hKc : IsCompact K := isCompact_cpoly _ _
  have hKu : LocallyIntegrable (K.indicator u) :=
    ((hu.1.integrableOn_compact_subset hK hKc).integrable_indicator
      hKc.isClosed.measurableSet).locallyIntegrable
  have hsub : ∀ z ∈ ball z₀ (2 * r), cpoly z (fun _ => ε) ⊆ K := by
    intro z hz w hw i
    have h1 : ‖w i - z i‖ ≤ ε := hw i
    have h2 : ‖z i - z₀ i‖ < 2 * r := by
      rw [mem_ball, dist_eq_norm] at hz
      exact lt_of_le_of_lt (norm_le_pi_norm (z - z₀) i) hz
    calc ‖w i - z₀ i‖ ≤ ‖w i - z i‖ + ‖z i - z₀ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * r := by linarith
  have heq : EqOn (moll ε u) (K.indicator u ⋆[mulL, volume] molC ε) (ball z₀ (2 * r)) :=
    fun z hz => moll_eq_conv u hε (hsub z hz)
  have hcs : ContDiff ℝ ∞ (K.indicator u ⋆[mulL, volume] molC ε) :=
    (hasCompactSupport_molC hε).contDiff_convolution_right mulL hKu (contDiff_molC ε)
  refine ⟨hcs.contDiffOn.congr heq, fun z hz => ?_⟩
  have hev : moll ε u =ᶠ[𝓝 z] (K.indicator u ⋆[mulL, volume] molC ε) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact heq hw
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
  refine differentiableAt_of_dbarJ_eq_zero (hcs.differentiable (by simp) z) fun j => ?_
  rw [dbarJ_conv hKu hε j z]
  have hpt : ∀ t, K.indicator u t * dbarJ j (molC ε) (z - t) =
      -(u t * dbarJ j (fun s => molC ε (z - s)) t) := by
    intro t
    rw [dbarJ_reflect]
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht]; ring
    · rw [indicator_of_notMem ht]
      have : z - t ∉ cpoly 0 (fun _ => ε) := fun h => ht (hsub z hz (mem_cpoly_sub.1 h))
      rw [dbarJ_of_eventually_zero j (molC_eventually_zero hε this)]
      ring
  simp_rw [hpt]
  rw [integral_neg, hu.2 j _ ?_ ?_ ?_, neg_zero]
  · exact (contDiff_molC ε).comp (contDiff_const.sub contDiff_id)
  · exact (hasCompactSupport_molC hε).comp_homeomorph (Homeomorph.subLeft z)
  · refine (closure_minimal ?_ (isCompact_cpoly z _).isClosed).trans ((hsub z hz).trans hK)
    intro t ht
    by_contra hnot
    exact ht (molC_eq_zero_of_notMem hε fun h => hnot (mem_cpoly_sub.1 h))

end SCV

end StableAdams.EtaleHomotopyType

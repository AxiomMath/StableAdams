module

public import StableAdams.Analysis.Complex.Pompeiu.CoordinateDbar
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Calculus of the operators `∂/∂z̄_j` on `ℂⁿ`

* `dbarJ_eq_of_differentiableAt`: `∂F/∂z̄_j (z) = dbarCLM (DF(z) ∘ ιⱼ)` for `ℝ`-differentiable `F`.
* `contDiffOn_dbarJ`: `∂F/∂z̄_j` is smooth where `F` is.
* `dbarJ_add`, `dbarJ_sub`, `dbarJ_congr`: linearity and locality.
* **`dbarJ_comm`**: `∂/∂z̄_i ∂/∂z̄_j F = ∂/∂z̄_j ∂/∂z̄_i F` for smooth `F` (symmetry of second
  derivatives).
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace SCV

open Artin (dbar dbarCLM)

variable {n : ℕ}

/-- The inclusion of the `j`-th coordinate line. -/
def incl (j : Fin n) : ℂ →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℂ))

lemma dbarJ_eq_of_differentiableAt {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n)
    (hF : DifferentiableAt ℝ F z) : dbarJ j F z = dbarCLM ((fderiv ℝ F z).comp (incl j)) := by
  have hu := hasFDerivAt_update (𝕜 := ℝ) z (i := j) (z j)
  have hF' : HasFDerivAt F (fderiv ℝ F z) (update z j (z j)) := by
    rw [update_eq_self]; exact hF.hasFDerivAt
  have h1 : HasFDerivAt (fun t => F (update z j t)) ((fderiv ℝ F z).comp (incl j)) (z j) := by
    have := hF'.comp (z j) hu
    exact this
  rw [dbarJ, Artin.dbar, h1.fderiv]

/-- The functional `φ ↦ dbarCLM (φ ∘ ιⱼ)`. -/
def dbarA (j : Fin n) : ((Fin n → ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
  dbarCLM.comp ((ContinuousLinearMap.compL ℝ ℂ (Fin n → ℂ) ℂ).flip (incl j))

lemma dbarA_apply (j : Fin n) (φ : (Fin n → ℂ) →L[ℝ] ℂ) : dbarA j φ = dbarCLM (φ.comp (incl j)) :=
  rfl

lemma dbarJ_eventuallyEq {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hF : DifferentiableOn ℝ F U) {z : Fin n → ℂ} (hz : z ∈ U) (j : Fin n) :
    dbarJ j F =ᶠ[𝓝 z] fun w => dbarA j (fderiv ℝ F w) := by
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [dbarA_apply, dbarJ_eq_of_differentiableAt j (hF.differentiableAt (hU.mem_nhds hw))]

/-- **Smoothness of `∂F/∂z̄_j`.** -/
theorem contDiffOn_dbarJ {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (j : Fin n) : ContDiffOn ℝ ∞ (dbarJ j F) U := by
  have h1 := hF.fderiv_of_isOpen (m := ∞) hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun w => dbarA j (fderiv ℝ F w)) U :=
    (dbarA j).contDiff.comp_contDiffOn h1
  refine h2.congr fun w hw => ?_
  rw [dbarA_apply, dbarJ_eq_of_differentiableAt j
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw))]

lemma dbarJ_add {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) : dbarJ j (fun w => F w + G w) z = dbarJ j F z + dbarJ j G z := by
  change dbarJ j (F + G) z = _
  rw [dbarJ_eq_of_differentiableAt j (hF.add hG), dbarJ_eq_of_differentiableAt j hF,
    dbarJ_eq_of_differentiableAt j hG, fderiv_add hF hG, ContinuousLinearMap.add_comp, map_add]

lemma dbarJ_sub {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) : dbarJ j (fun w => F w - G w) z = dbarJ j F z - dbarJ j G z := by
  change dbarJ j (F - G) z = _
  rw [dbarJ_eq_of_differentiableAt j (hF.sub hG), dbarJ_eq_of_differentiableAt j hF,
    dbarJ_eq_of_differentiableAt j hG, fderiv_sub hF hG, ContinuousLinearMap.sub_comp, map_sub]

lemma dbarJ_congr {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (h : F =ᶠ[𝓝 z] G) :
    dbarJ j F z = dbarJ j G z := by
  have hc : Continuous fun t : ℂ => update z j t := by fun_prop
  have h1 : (fun t => F (update z j t)) =ᶠ[𝓝 (z j)] fun t => G (update z j t) := by
    have := hc.continuousAt (x := z j)
    rw [ContinuousAt, update_eq_self] at this
    exact this.eventually h
  rw [dbarJ, dbarJ, Artin.dbar, Artin.dbar, h1.fderiv_eq]

lemma dbarJ_of_eventually_zero {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n)
    (h : F =ᶠ[𝓝 z] fun _ => 0) : dbarJ j F z = 0 := by
  rw [dbarJ_congr j h, dbarJ, Artin.dbar]
  simp

/-- **The operators `∂/∂z̄_i` and `∂/∂z̄_j` commute on smooth functions.** -/
theorem dbarJ_comm {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {z : Fin n → ℂ} (hz : z ∈ U) (i j : Fin n) :
    dbarJ i (dbarJ j F) z = dbarJ j (dbarJ i F) z := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_of_isOpen (m := ∞) hU (by simp)).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hz)
  set D2 := fderiv ℝ (fderiv ℝ F) z
  have hDG : ∀ j : Fin n, HasFDerivAt (dbarJ j F) ((dbarA j).comp D2) z := fun j =>
    ((dbarA j).hasFDerivAt.comp z hd2.hasFDerivAt).congr_of_eventuallyEq
      (dbarJ_eventuallyEq hU hFd hz j)
  have hsym : ∀ v w, D2 v w = D2 w v :=
    (hF.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  rw [dbarJ_eq_of_differentiableAt i (hDG j).differentiableAt, (hDG j).fderiv,
    dbarJ_eq_of_differentiableAt j (hDG i).differentiableAt, (hDG i).fderiv]
  simp only [Artin.dbarCLM_apply, ContinuousLinearMap.comp_apply, dbarA_apply]
  rw [hsym (incl j 1) (incl i 1), hsym (incl j 1) (incl i Complex.I),
    hsym (incl j Complex.I) (incl i 1), hsym (incl j Complex.I) (incl i Complex.I)]
  ring

end SCV

end StableAdams.EtaleHomotopyType

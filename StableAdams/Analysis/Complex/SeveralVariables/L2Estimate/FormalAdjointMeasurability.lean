module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.FormalAdjointMollification
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Measurability of the mollified weak value of `ϑ₁₂`

* `continuousOn_dzJ_phC`: for `φ` smooth on an open `Ω`, `∂φ/∂z_j` is continuous on `Ω`;
* `aesm_Vmoll`: `Vmoll φ ψ w b` is a.e. strongly measurable for every weighted measure `wmeas Ω u`
  when `w` and the `b j` are a.e. strongly measurable.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

lemma continuousOn_dzJ_phC {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ : (Fin n → ℂ) → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ Ω) (j : Fin n) : ContinuousOn (fun z => dzJ j (phC φ) z) Ω := by
  have h1 : ContDiffOn ℝ ∞ (phC φ) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  have h2 : ContinuousOn (fderiv ℝ (phC φ)) Ω := h1.continuousOn_fderiv_of_isOpen hΩ (by simp)
  exact dzCLM.continuous.comp_continuousOn
    ((ContinuousLinearMap.compL ℝ ℂ (Fin n → ℂ) ℂ).flip (SCV.incl j) |>.continuous.comp_continuousOn h2)

section main

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ ψ : (Fin n → ℂ) → ℝ}
  (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
  (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 + Real.exp (ψ z)) *
      ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
  {L : Set (Fin n → ℂ)} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
  {b : Fin n → (Fin n → ℂ) → ℂ} (hb : ∀ j, MemLp (b j) 2 volume)
  (hbL : ∀ j, ∀ z ∉ L, b j z = 0)
  {w : (Fin n → ℂ) → ℂ} (hw : MemLp w 2 volume) (hwL : ∀ z ∉ L, w z = 0)
  (hD : ∀ u, IsTest u → ∑ j, ∫ z, b j z * dzJ j u z = -∫ z, w z * u z)
  {c : Fin n → Fin n → (Fin n → ℂ) → ℂ} (hc : ∀ j k, MemLp (c j k) 2 volume)
  (hcL : ∀ j k, ∀ z ∉ L, c j k z = 0)
  (hC : ∀ j k u, IsTest u →
    ∫ z, (b k z * SCV.dbarJ j u z - b j z * SCV.dbarJ k u z) = -∫ z, c j k z * u z)

lemma aesm_Vmoll {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ ψ : (Fin n → ℂ) → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {w : (Fin n → ℂ) → ℂ}
    (hw : AEStronglyMeasurable w volume) {b : Fin n → (Fin n → ℂ) → ℂ}
    (hb : ∀ j, AEStronglyMeasurable (b j) volume) (u : (Fin n → ℂ) → ℝ) :
    AEStronglyMeasurable (Vmoll φ ψ w b) (wmeas Ω u) := by
  refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
  have hm := hΩ.measurableSet
  have he : AEStronglyMeasurable (fun z => (Real.exp (-ψ z) : ℂ)) (volume.restrict Ω) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg)).aestronglyMeasurable hm
  have hs : AEStronglyMeasurable (fun z => ∑ j, dzJ j (phC fun w => φ w - ψ w) z * b j z)
      (volume.restrict Ω) := by
    have : (fun z => ∑ j, dzJ j (phC fun w => φ w - ψ w) z * b j z) =
        ∑ j, fun z => dzJ j (phC fun w => φ w - ψ w) z * b j z := by
      funext z; simp
    rw [this]
    exact Finset.aestronglyMeasurable_sum _ fun j _ =>
      ((continuousOn_dzJ_phC hΩ (hφ.sub hψ) j).aestronglyMeasurable hm).mul
        ((hb j).mono_measure Measure.restrict_le_self)
  exact (he.mul ((hw.mono_measure Measure.restrict_le_self).sub hs)).neg

end main

end L2

end StableAdams.EtaleHomotopyType

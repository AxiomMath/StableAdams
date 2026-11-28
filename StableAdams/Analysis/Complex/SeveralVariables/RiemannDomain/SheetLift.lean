module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Measure
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Sheet
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Operations on lifts

* `lb` is linear and `lb (p_* F) = F` for `F` vanishing off the sheet (`lb_pushF`).
* `quasiMeasurePreserving_q`: `q` pushes `μX` forward to a measure absolutely continuous with respect to
  Lebesgue measure, so lifts of measurable functions are measurable (`aestronglyMeasurable_lb`).
* `theta12X_lb`: `ϑ₁₂` on `X` commutes with lifts.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  {x : X} {W : Set (Fin n → ℂ)}

lemma lb_sub (G H : (Fin n → ℂ) → ℂ) (y : X) :
    lb hq x W (fun z => G z - H z) y = lb hq x W G y - lb hq x W H y := by
  by_cases hy : y ∈ sheet hq x W
  · simp [lb_of_mem hq hy]
  · simp [lb_of_notMem hq hy]

lemma lb_mul_left (a : (Fin n → ℂ) → ℂ) (G : (Fin n → ℂ) → ℂ) (y : X) :
    lb hq x W (fun z => a z * G z) y = a (q y) * lb hq x W G y := by
  by_cases hy : y ∈ sheet hq x W
  · simp [lb_of_mem hq hy]
  · simp [lb_of_notMem hq hy]

lemma lb_neg (G : (Fin n → ℂ) → ℂ) (y : X) :
    lb hq x W (fun z => -G z) y = -lb hq x W G y := by
  by_cases hy : y ∈ sheet hq x W
  · simp [lb_of_mem hq hy]
  · simp [lb_of_notMem hq hy]

lemma lb_sum {ι : Type*} (s : Finset ι) (G : ι → (Fin n → ℂ) → ℂ) (y : X) :
    lb hq x W (fun z => ∑ i ∈ s, G i z) y = ∑ i ∈ s, lb hq x W (G i) y := by
  by_cases hy : y ∈ sheet hq x W
  · simp [lb_of_mem hq hy]
  · simp [lb_of_notMem hq hy]

include hfin in
/-- **Lifting back a fibre sum.** -/
lemma lb_pushF (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    {F : X → ℂ} (hF : ∀ y ∉ sheet hq x W, F y = 0) (y : X) :
    lb hq x W (pushF q F) y = F y := by
  by_cases hy : y ∈ sheet hq x W
  · rw [lb_of_mem hq hy, pushF_of_sheet hq hfin hWs hF,
      indicator_of_mem (q_of_mem_sheet hq hWs hy).1, (q_of_mem_sheet hq hWs hy).2]
  · rw [lb_of_notMem hq hy, hF y hy]

section meas

variable [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hfin in
/-- **`q` is quasi-measure-preserving from `μX` to Lebesgue measure.** -/
lemma quasiMeasurePreserving_q :
    Measure.QuasiMeasurePreserving (fun y => (q y : Fin n → ℂ)) (muX hΩ hq hsurj hne) volume := by
  have hm : Measurable fun y => (q y : Fin n → ℂ) :=
    (continuous_subtype_val.comp hq.continuous).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [Measure.map_apply hm hA]
  have hI : Measurable (((fun y => (q y : Fin n → ℂ)) ⁻¹' A).indicator (1 : X → ℝ≥0∞)) :=
    measurable_const.indicator (hm hA)
  rw [← lintegral_indicator_one (hm hA), lintegral_muX hΩ hq hfin hsurj hne hI]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have hAc : ∀ᵐ z ∂volume, z ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [hAc] with z hz
  refine pushF_eq_zero fun y hy => ?_
  simp only [indicator_apply_eq_zero, mem_preimage]
  intro h; exact absurd (hy ▸ h) hz

include hΩ hfin in
lemma aestronglyMeasurable_lb (hW : IsOpen W)
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    {G : (Fin n → ℂ) → ℂ} (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (lb hq x W G) (muX hΩ hq hsurj hne) := by
  classical
  have h1 : AEStronglyMeasurable (fun y => G (q y)) (muX hΩ hq hsurj hne) :=
    hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_q hΩ hq hfin hsurj hne)
  have hS : MeasurableSet (sheet hq x W) := (isOpen_sheet hΩ hq hW hWs).measurableSet
  refine (h1.indicator hS).congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ sheet hq x W
  · simp [lb_of_mem hq hy, indicator_of_mem hy]
  · simp [lb_of_notMem hq hy, indicator_of_notMem hy]

end meas

lemma dzX_sum {ι : Type*} (s : Finset ι) {H : ι → X → ℂ} (hH : ∀ i ∈ s, SmoothX hq (H i))
    (j : Fin n) (y : X) : dzX hq j (fun y' => ∑ i ∈ s, H i y') y = ∑ i ∈ s, dzX hq j (H i) y := by
  show dzJ j (fun z => ∑ i ∈ s, lift hq (H i) y z) (q y : Fin n → ℂ) =
    ∑ i ∈ s, dzJ j (lift hq (H i) y) (q y : Fin n → ℂ)
  exact dzJ_finset_sum s j fun i hi => (hH i hi y).differentiableAt (by simp)

lemma dbarX_sum {ι : Type*} (s : Finset ι) {H : ι → X → ℂ} (hH : ∀ i ∈ s, SmoothX hq (H i))
    (j : Fin n) (y : X) :
    dbarX hq j (fun y' => ∑ i ∈ s, H i y') y = ∑ i ∈ s, dbarX hq j (H i) y := by
  show SCV.dbarJ j (fun z => ∑ i ∈ s, lift hq (H i) y z) (q y : Fin n → ℂ) =
    ∑ i ∈ s, SCV.dbarJ j (lift hq (H i) y) (q y : Fin n → ℂ)
  exact dbarJ_finset_sum s j fun i hi => (hH i hi y).differentiableAt (by simp)

include hΩ in
lemma theta12X_sum {φ₁ φ₂ : (Fin n → ℂ) → ℝ} (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω) {ι : Type*}
    (s : Finset ι) {F : ι → Fin n → X → ℂ} (hF : ∀ i ∈ s, ∀ j, SmoothX hq (F i j)) (y : X) :
    theta12X hq φ₁ φ₂ (fun j y' => ∑ i ∈ s, F i j y') y = ∑ i ∈ s, theta12X hq φ₁ φ₂ (F i) y := by
  simp only [theta12X]
  have h1 : ∀ j, dzX hq j (fun y' => wt φ₂ (q y') * ∑ i ∈ s, F i j y') y =
      ∑ i ∈ s, dzX hq j (fun y' => wt φ₂ (q y') * F i j y') y := fun j => by
    simp_rw [Finset.mul_sum]
    exact dzX_sum hq s (fun i hi => (smoothX_wt hΩ hq hφ₂).mul' hq (hF i hi j)) j y
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]

variable [T2Space X]

include hΩ in
/-- **`ϑ₁₂` commutes with lifts.** -/
lemma theta12X_lb (hW : IsOpen W)
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    (φ₁ φ₂ : (Fin n → ℂ) → ℝ) {G : Fin n → (Fin n → ℂ) → ℂ} (hGW : ∀ j, tsupport (G j) ⊆ W)
    (y : X) :
    theta12X hq φ₁ φ₂ (fun j => lb hq x W (G j)) y = lb hq x W (theta12 φ₁ φ₂ G) y := by
  simp only [theta12X]
  have h1 : ∀ j, (fun y' => wt φ₂ (q y') * lb hq x W (G j) y') =
      lb hq x W (fun z => wt φ₂ z * G j z) := fun j => by
    funext y'; rw [lb_mul_left]
  simp_rw [h1]
  have h2 : ∀ j, dzX hq j (lb hq x W (fun z => wt φ₂ z * G j z)) y =
      lb hq x W (dzJ j fun z => wt φ₂ z * G j z) y := fun j =>
    dzX_lb hΩ hq hW hWs ((tsupport_mul_subset_right _ _).trans (hGW j)) j y
  simp_rw [h2]
  rw [← lb_sum, ← lb_mul_left, ← lb_neg]
  rfl

end RDom

end StableAdams.EtaleHomotopyType

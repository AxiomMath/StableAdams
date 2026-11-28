module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Calculus
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSum
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Compactly supported smooth functions on `X`

* `SmoothX` is closed under the algebra operations, conjugation, finite sums and `∂`, `∂̄`.
  Pullbacks of functions smooth on `Ω` are smooth on `X`.
* `NiceX F`: `F` is smooth on `X` with compact support.
* **`integral_pushF_mul_dzX`**: integration by parts for `∂ⱼ` on `X`.
* `integrable_pushF`: fibre sums of products with a compactly supported factor are integrable.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)

lemma SmoothX.sub {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) :
    SmoothX hq fun x => F x - G x := fun x => (hF x).sub (hG x)

lemma SmoothX.neg {F : X → ℂ} (hF : SmoothX hq F) : SmoothX hq fun x => -F x :=
  fun x => (hF x).neg

lemma SmoothX.mul' {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) :
    SmoothX hq fun x => F x * G x := fun x => (hF x).mul (hG x)

lemma SmoothX.conj {F : X → ℂ} (hF : SmoothX hq F) : SmoothX hq fun x => conj (F x) := fun x =>
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (hF x)

lemma SmoothX.sum {ι : Type*} (s : Finset ι) {F : ι → X → ℂ} (hF : ∀ i ∈ s, SmoothX hq (F i)) :
    SmoothX hq fun x => ∑ i ∈ s, F i x := fun x =>
  ContDiffAt.sum fun i hi => hF i hi x

include hΩ in
/-- Pullbacks of complex functions smooth on `Ω`. -/
lemma smoothX_pullback {g : (Fin n → ℂ) → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) :
    SmoothX hq fun y => g (q y) :=
  SmoothX.pullback hΩ hq fun z hz => hg.contDiffAt (hΩ.mem_nhds hz)

include hΩ in
lemma smoothX_wt {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) :
    SmoothX hq fun y => wt φ (q y) :=
  smoothX_pullback hΩ hq (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Real.contDiff_exp.comp_contDiffOn hφ.neg))

/-- Smooth compactly supported functions on `X`. -/
def NiceX (F : X → ℂ) : Prop := SmoothX hq F ∧ HasCompactSupport F

lemma NiceX.mul_left {F G : X → ℂ} (hF : SmoothX hq F) (hG : NiceX hq G) :
    NiceX hq fun x => F x * G x := ⟨hF.mul' hq hG.1, hG.2.mul_left⟩

lemma NiceX.mul_right {F G : X → ℂ} (hF : NiceX hq F) (hG : SmoothX hq G) :
    NiceX hq fun x => F x * G x := ⟨hF.1.mul' hq hG, hF.2.mul_right⟩

lemma NiceX.sub {F G : X → ℂ} (hF : NiceX hq F) (hG : NiceX hq G) :
    NiceX hq fun x => F x - G x := ⟨hF.1.sub hq hG.1, hF.2.sub hG.2⟩

lemma NiceX.neg {F : X → ℂ} (hF : NiceX hq F) : NiceX hq fun x => -F x :=
  ⟨hF.1.neg hq, hF.2.neg⟩

lemma NiceX.sum {ι : Type*} (s : Finset ι) {F : ι → X → ℂ} (hF : ∀ i, NiceX hq (F i)) :
    NiceX hq fun x => ∑ i ∈ s, F i x := by
  refine ⟨SmoothX.sum hq s fun i _ => (hF i).1, ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).2.add ih

include hΩ in
lemma NiceX.dbarX {F : X → ℂ} (hF : NiceX hq F) (j : Fin n) : NiceX hq (dbarX hq j F) :=
  ⟨hF.1.dbarX hΩ hq j, hF.2.mono' ((subset_tsupport _).trans (tsupport_dbarX_subset hΩ hq F j))⟩

include hΩ in
lemma NiceX.dzX {F : X → ℂ} (hF : NiceX hq F) (j : Fin n) : NiceX hq (dzX hq j F) :=
  ⟨hF.1.dzX hΩ hq j, hF.2.mono' ((subset_tsupport _).trans (tsupport_dzX_subset hΩ hq F j))⟩

lemma NiceX.conj {F : X → ℂ} (hF : NiceX hq F) : NiceX hq fun x => conj (F x) :=
  ⟨hF.1.conj hq, hF.2.comp_left (map_zero _)⟩

include hΩ hfin in
lemma integrable_pushF (hsurj : Surjective q) {F : X → ℂ} (hF : NiceX hq F) :
    Integrable (pushF q F) := by
  have h := (isTestOn_pushF hΩ hq hfin hsurj hF.1 hF.2).1
  exact h.1.continuous.integrable_of_hasCompactSupport h.2

include hΩ hfin in
lemma pushF_dzX (hsurj : Surjective q) {H : X → ℂ} (hH : SmoothX hq H)
    (hc : HasCompactSupport H) (j : Fin n) (z : Fin n → ℂ) :
    pushF q (dzX hq j H) z = dzJ j (pushF q H) z := by
  by_cases hz : z ∈ Ω
  · obtain ⟨x₀, hx₀⟩ := hsurj ⟨z, hz⟩
    have := (dzJ_pushF hΩ hq hfin hH j x₀).symm
    rwa [hx₀] at this
  · have h1 : pushF q (dzX hq j H) z = 0 :=
      pushF_eq_zero fun x hx => absurd (hx ▸ (q x).2) hz
    have h2 : z ∉ tsupport (pushF q H) := fun h =>
      hz ((isTestOn_pushF hΩ hq hfin hsurj hH hc).2 h)
    rw [h1, dzJ_of_notMem_tsupport j h2]

lemma integral_dzJ_test {G : (Fin n → ℂ) → ℂ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (j : Fin n) : ∫ z, dzJ j G z = 0 := by
  have h := integral_mul_dzJ (F := fun _ => (1 : ℂ)) (j := j) contDiff_const (hG.of_le (by simp))
    (Or.inr hc)
  simp only [one_mul] at h
  rw [h]
  simp [dzJ]

include hΩ hfin in
/-- **Integration by parts for `∂ⱼ` on `X`.** -/
theorem integral_pushF_mul_dzX (hsurj : Surjective q) {F G : X → ℂ} (hF : SmoothX hq F)
    (hG : SmoothX hq G) (hc : HasCompactSupport F ∨ HasCompactSupport G) (j : Fin n) :
    ∫ z, pushF q (fun x => F x * dzX hq j G x) z =
      -∫ z, pushF q (fun x => dzX hq j F x * G x) z := by
  have hcH : HasCompactSupport fun x => F x * G x := by
    rcases hc with h | h
    · exact h.mul_right
    · exact h.mul_left
  have hH : SmoothX hq fun x => F x * G x := hF.mul hq hG
  have hn1 : NiceX hq fun x => F x * dzX hq j G x := by
    rcases hc with h | h
    · exact NiceX.mul_right hq ⟨hF, h⟩ (hG.dzX hΩ hq j)
    · exact NiceX.mul_left hq hF (NiceX.dzX hΩ hq ⟨hG, h⟩ j)
  have hn2 : NiceX hq fun x => dzX hq j F x * G x := by
    rcases hc with h | h
    · exact NiceX.mul_right hq (NiceX.dzX hΩ hq ⟨hF, h⟩ j) hG
    · exact NiceX.mul_left hq (hF.dzX hΩ hq j) ⟨hG, h⟩
  have hsum : ∀ z, pushF q (fun x => F x * dzX hq j G x) z +
      pushF q (fun x => dzX hq j F x * G x) z =
      dzJ j (pushF q fun x => F x * G x) z := fun z => by
    rw [← pushF_add hfin, ← pushF_dzX hΩ hq hfin hsurj hH hcH j z]
    congr 1; funext x
    simp only [Pi.add_apply, dzX_mul hΩ hq hF hG j x]
    ring
  have h0 := integral_dzJ_test (isTestOn_pushF hΩ hq hfin hsurj hH hcH).1.1
    (isTestOn_pushF hΩ hq hfin hsurj hH hcH).1.2 j
  simp_rw [← hsum] at h0
  rw [integral_add (integrable_pushF hΩ hq hfin hsurj hn1)
    (integrable_pushF hΩ hq hfin hsurj hn2)] at h0
  exact eq_neg_of_add_eq_zero_left h0

end RDom

end StableAdams.EtaleHomotopyType

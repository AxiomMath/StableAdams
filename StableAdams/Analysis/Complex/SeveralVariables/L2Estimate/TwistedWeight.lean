module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.Wirtinger.Calculus

@[expose] public section

/-!
# Auxiliary lemmas for the twisted weights

* `dzJ_add'`, `dzJ_const_mul'`: `∂/∂z_j` is additive and `ℂ`-linear at points of
  differentiability;
* `inner_single`: pairing `Pi.single k A` with `a` coordinatewise gives `⟪A, a k⟫`;
* `contDiffOn_w1`, `contDiffOn_w2`: the twisted weights `φ - 2ψ` and `φ - ψ` are smooth on `Ω`;
* `wt_mul_wtInv`: `e^{-φ} e^{φ} = 1`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

section forms

variable {n : ℕ}

open SCV

lemma dzJ_add' {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dzJ j (fun w => F w + G w) z = dzJ j F z + dzJ j G z := by
  rw [dzJ_eq_dirD, dzJ_eq_dirD, dzJ_eq_dirD, dirD_add _ hF hG, dirD_add _ hF hG]; ring

lemma dzJ_const_mul' {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (c : ℂ)
    (hF : DifferentiableAt ℝ F z) : dzJ j (fun w => c * F w) z = c * dzJ j F z := by
  rw [dzJ_eq_dirD, dzJ_eq_dirD, dirD_const_mul _ _ hF, dirD_const_mul _ _ hF]; ring

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ₁ φ₂ : (Fin n → ℂ) → ℝ}
  (hφ₁ : ContDiffOn ℝ ∞ φ₁ Ω) (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω)

end forms

section closed

variable {n : ℕ}

open SCV

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ₂ : (Fin n → ℂ) → ℝ}
  (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω)

lemma inner_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (k : ι) (A : E) (a : PiLp 2 (fun _ : ι => E)) :
    ∑ i, ⟪(Pi.single k A : ι → E) i, a i⟫_ℂ = ⟪A, a k⟫_ℂ := by
  rw [Finset.sum_eq_single k (fun i _ hik => by simp [Pi.single_eq_of_ne hik]) (by simp)]
  simp

end closed

section main

variable {n : ℕ}

open SCV

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ ψ : (Fin n → ℂ) → ℝ}
  (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)

include hφ hψ in
lemma contDiffOn_w1 : ContDiffOn ℝ ∞ (fun z => φ z - 2 * ψ z) Ω :=
  hφ.sub (contDiffOn_const.mul hψ)

include hφ hψ in
lemma contDiffOn_w2 : ContDiffOn ℝ ∞ (fun z => φ z - ψ z) Ω := hφ.sub hψ

end main

section weak

variable {n : ℕ}

open SCV

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)

lemma wt_mul_wtInv (φ₂ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : wt φ₂ z * wtInv φ₂ z = 1 := by
  simp only [wt, wtInv]; rw [← Complex.ofReal_mul, ← Real.exp_add]; simp

variable {φ ψ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)

end weak

end L2

end StableAdams.EtaleHomotopyType

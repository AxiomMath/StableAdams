module

public import StableAdams.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Wirtinger.Calculus

@[expose] public section

/-!
# The twisted derivative and the complex Hessian on `ℂⁿ`

For a smooth real weight `φ`, `wt φ = e^{-φ}`.
`δ_j w = ∂w/∂z_j - (∂φ/∂z_j) w` is the twisted derivative (`deltaJ`), and
`hessC φ j k = ∂²φ/∂z_j∂z̄_k`.

* `dbarJ_deltaJ` (commutator): `∂/∂z̄_k (δ_j w) = δ_j (∂w/∂z̄_k) - φ_{jk̄} w`.
* `conj_hessC`: `conj φ_{jk̄} = φ_{kj̄}`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

/-- `φ` as a complex function. -/
def phC (φ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℂ := (φ z : ℂ)

/-- The weight `e^{-φ}`. -/
def wt (φ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℂ := (Real.exp (-φ z) : ℂ)

/-- The twisted derivative `δ_j w = ∂_j w - φ_j w`. -/
def deltaJ (φ : (Fin n → ℂ) → ℝ) (j : Fin n) (w : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  dzJ j w z - dzJ j (phC φ) z * w z

/-- The complex Hessian `φ_{jk̄} = ∂²φ/∂z_j∂z̄_k`. -/
def hessC (φ : (Fin n → ℂ) → ℝ) (j k : Fin n) (z : Fin n → ℂ) : ℂ := dbarJ k (dzJ j (phC φ)) z

/-- Smooth compactly supported functions. -/
def Nice (F : (Fin n → ℂ) → ℂ) : Prop := ContDiff ℝ ∞ F ∧ HasCompactSupport F

section smooth

variable {φ : (Fin n → ℂ) → ℝ}

lemma contDiff_phC (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (phC φ) :=
  Complex.ofRealCLM.contDiff.comp hφ

lemma contDiff_dzJ {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (j : Fin n) :
    ContDiff ℝ ∞ (dzJ j F) := by
  have : dzJ j F = fun w => (1 / 2 : ℂ) * (dirD (Pi.single j 1) F w -
      Complex.I * dirD (Pi.single j Complex.I) F w) := funext fun w => dzJ_eq_dirD j F w
  rw [this]
  exact contDiff_const.mul ((contDiff_dirD hF _).sub (contDiff_const.mul (contDiff_dirD hF _)))

lemma contDiff_dbarJ' {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (j : Fin n) :
    ContDiff ℝ ∞ (dbarJ j F) :=
  contDiffOn_univ.1 (contDiffOn_dbarJ isOpen_univ hF.contDiffOn j)

end smooth

/-- **The commutator `[∂̄_k, δ_j] = -φ_{jk̄}`.** -/
theorem dbarJ_deltaJ {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {w : (Fin n → ℂ) → ℂ}
    (hw : ContDiff ℝ ∞ w) (j k : Fin n) (z : Fin n → ℂ) :
    dbarJ k (deltaJ φ j w) z = deltaJ φ j (dbarJ k w) z - hessC φ j k z * w z := by
  have hd1 : DifferentiableAt ℝ (dzJ j w) z := (contDiff_dzJ hw j).differentiable (by simp) z
  have hd2 : DifferentiableAt ℝ (dzJ j (phC φ)) z :=
    (contDiff_dzJ (contDiff_phC hφ) j).differentiable (by simp) z
  have hd3 : DifferentiableAt ℝ w z := hw.differentiable (by simp) z
  have hd4 : DifferentiableAt ℝ (fun z => dzJ j (phC φ) z * w z) z := hd2.mul hd3
  change dbarJ k (fun z => dzJ j w z - dzJ j (phC φ) z * w z) z = _
  rw [dbarJ_sub k hd1 hd4, dbarJ_mul k hd2 hd3, dbarJ_dzJ_comm hw, deltaJ, hessC]
  ring

/-- **Hermitian symmetry of the complex Hessian of a real function.** -/
theorem conj_hessC {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (j k : Fin n) (z : Fin n → ℂ) :
    conj (hessC φ j k z) = hessC φ k j z := by
  have hpd : ∀ w, DifferentiableAt ℝ (phC φ) w := fun w =>
    (contDiff_phC hφ).differentiable (by simp) w
  have hconj : (fun w => conj (phC φ w)) = phC φ := by
    funext w; simp [phC]
  have h1 : (fun w => conj (dzJ j (phC φ) w)) = dbarJ j (phC φ) := by
    funext w
    have := dbarJ_conj j (hpd w)
    rw [hconj] at this
    exact this.symm
  have hdz : DifferentiableAt ℝ (dzJ j (phC φ)) z :=
    (contDiff_dzJ (contDiff_phC hφ) j).differentiable (by simp) z
  rw [hessC, ← dzJ_conj k hdz, h1, hessC, dbarJ_dzJ_comm (contDiff_phC hφ)]

end L2

end StableAdams.EtaleHomotopyType

module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.ComplexHessian
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The formal adjoint of `∂̄`

For a real weight `φ` and a `(0,1)`-form `f = (f_j)` on `ℂⁿ`, `theta φ f = -∑ⱼ δ_j f_j` is the
formal adjoint `ϑ_φ` of `∂̄` in `L²(e^{-φ})`. `Nice.dbarJ`: `∂̄_j` preserves smooth compactly
supported functions.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ} {φ : (Fin n → ℂ) → ℝ}

lemma Nice.dbarJ {F : (Fin n → ℂ) → ℂ} (hF : Nice F) (j : Fin n) : Nice (SCV.dbarJ j F) := by
  have hfd : HasCompactSupport (fderiv ℝ F) := hF.2.fderiv ℝ
  refine ⟨contDiff_dbarJ' hF.1 j, hfd.mono fun z hz => ?_⟩
  intro h0; apply hz
  rw [dbarJ_eq_of_differentiableAt j (hF.1.differentiable (by simp) z), h0]; simp

/-- The formal adjoint of `∂̄`. -/
def theta (φ : (Fin n → ℂ) → ℝ) (f : Fin n → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  -∑ j, deltaJ φ j (f j) z

end L2

end StableAdams.EtaleHomotopyType

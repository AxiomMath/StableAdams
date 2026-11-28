module

public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Germ.AtOrigin

@[expose] public section

/-!
# Polynomials under linear changes of coordinates

* `exists_poly_comp_linear`: a polynomial in `n` variables composed with a linear map of `ℂⁿ` is
  again a polynomial.
* `differentiable_eval`: polynomial functions are holomorphic.
* `sepHolOn_of_differentiableOn`: a function holomorphic on an open set is separately holomorphic
  there.
-/

noncomputable section

open Set Filter Topology Metric

namespace StableAdams.EtaleHomotopyType

namespace SCV

variable {n : ℕ}

/-- Holomorphic functions are separately holomorphic. -/
lemma sepHolOn_of_differentiableOn {G : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) : SepHolOn G U := by
  intro z hz i
  have hGz : DifferentiableAt ℂ G (Function.update z i (z i)) := by
    rw [Function.update_eq_self]; exact hG.differentiableAt (hU.mem_nhds hz)
  exact hGz.comp (z i) (hasFDerivAt_update z (z i)).differentiableAt

lemma differentiable_eval (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun z : Fin n → ℂ => MvPolynomial.eval z p := fun z => by
  have := (AnalyticLocal.analyticAt_mvPolynomial_eval p 0 z).differentiableAt
  simpa using this

/-- Polynomials composed with linear maps are polynomials. -/
lemma exists_poly_comp_linear (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x, MvPolynomial.eval x q = MvPolynomial.eval (L x) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun x => by simp [hp', hq']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * ∑ j, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j, fun x => ?_⟩
    rw [map_mul, map_mul, hp', MvPolynomial.eval_X, map_sum]
    congr 1
    have hx : x = ∑ j, x j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]

end SCV

end StableAdams.EtaleHomotopyType

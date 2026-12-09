/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Topology.Algebra.MvPolynomial
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The polynomial map of a base coordinate change

* `eval_curveSigma`: for a family `G : ℂ[x₀, …, x_n] → A` with projection `σ = curveSigma G` and a
  base polynomial `p ∈ ℂ[x₁, …, x_n]`, evaluating `p` at `σ χ` gives `χ (G (rename Fin.succ p))`;
* `baseMap T`: for an automorphism `T` of `ℂ[x₁, …, x_n]`, the map `z ↦ (eval z (T⁻¹ xⱼ))ⱼ` of
  `ℂⁿ`. It is continuous (`continuous_baseMap`) and `eval (baseMap T z) p = eval z (T⁻¹ p)`
  (`eval_baseMap`).
-/

noncomputable section

open MvPolynomial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ}

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Evaluation at the projection is the family applied to the base polynomial. -/
theorem eval_curveSigma {n : ℕ} (G : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] A) (χ : AffPt A)
    (p : MvPolynomial (Fin n) ℂ) : MvPolynomial.eval (curveSigma G χ) p = χ (G (rename Fin.succ p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X, rename_X]; rfl

/-- The polynomial map of the base given by `T⁻¹` on coordinates. -/
def baseMap {n : ℕ} (T : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => MvPolynomial.eval z (T.symm (X j))

theorem eval_baseMap {n : ℕ} (T : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ)
    (p : MvPolynomial (Fin n) ℂ) : MvPolynomial.eval (baseMap T z) p = MvPolynomial.eval z (T.symm p) := by
  have h : (aeval (baseMap T z) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) = (aeval z).comp T.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro _
    simp [baseMap, MvPolynomial.aeval_eq_eval]
  have := congrArg (fun φ => φ p) h
  simpa [MvPolynomial.aeval_eq_eval] using this

theorem continuous_baseMap {n : ℕ} (T : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :
    Continuous (baseMap T) :=
  continuous_pi fun _ => MvPolynomial.continuous_eval _

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

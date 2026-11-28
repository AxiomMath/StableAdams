/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Evaluation at the coordinate map

* `eval_coordMap`: for `G : ℂ[x₁, …, x_n] → A` and a point `χ` of `A`, evaluating a polynomial `p`
  at `AffPt.coordMap G χ` gives `χ (G p)`.
-/

noncomputable section

open MvPolynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ}

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Evaluation at the coordinate map is the family applied to the polynomial. -/
lemma eval_coordMap {n : ℕ} (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (χ : AffPt A) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (AffPt.coordMap G χ) p = χ (G p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X]; rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

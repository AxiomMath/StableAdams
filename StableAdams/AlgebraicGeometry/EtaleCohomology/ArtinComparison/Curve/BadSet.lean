module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Polynomials with unit leading coefficient are nonzero

`ne_zero_of_unit_lc`: a polynomial `H ∈ ℂ[x₀]` whose leading coefficient in `x₀` is a unit is
nonzero.
-/

noncomputable section

open Set CategoryTheory MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A]

lemma ne_zero_of_unit_lc {H : MvPolynomial (Fin 1) ℂ} (hH : IsUnit (finSuccEquiv ℂ 0 H).leadingCoeff) :
    H ≠ 0 := by
  rintro rfl
  simp at hH

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

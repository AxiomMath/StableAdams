module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite maps from polynomial rings pass to quotients

* `finite_comp_quot`: if `g : ℂ[x₁, …, x_s] → A` is finite, so is its composite with the quotient
  map `A → A ⧸ P` for every ideal `P`.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsNoetherianRing A]

variable {A}

lemma finite_comp_quot {s : ℕ} (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A) (hfin : (g : MvPolynomial (Fin s) ℂ →+* A).Finite)
    (P : Ideal A) : (((Ideal.Quotient.mkₐ ℂ P).comp g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A ⧸ P) :
      MvPolynomial (Fin s) ℂ →+* A ⧸ P).Finite :=
  RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hfin

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

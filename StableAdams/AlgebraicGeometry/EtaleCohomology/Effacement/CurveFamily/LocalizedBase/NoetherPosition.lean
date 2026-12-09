/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Complex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The leading coefficient and degree in the curve coordinate

For `e ∈ ℂ[x₀, y₁, …, y_{m'}]`:

* `lcX e`: the `x₀`-leading coefficient of `e`, a polynomial in `ℂ[y]`;
* `degX e`: the `x₀`-degree of `e`.
-/

noncomputable section

open MvPolynomial Polynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ}

/-- The `x₀`-leading coefficient of `e`, a base polynomial. -/
abbrev lcX (e : MvPolynomial (Fin (m' + 1)) ℂ) : MvPolynomial (Fin m') ℂ := (finSuccEquiv ℂ m' e).leadingCoeff

/-- The `x₀`-degree of `e`. -/
abbrev degX (e : MvPolynomial (Fin (m' + 1)) ℂ) : ℕ := (finSuccEquiv ℂ m' e).natDegree

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

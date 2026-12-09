/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Span
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ideal of a curve family restricted over a hypersurface of the base

Let `G' : ℂ[x₀, x₁, …, x_{m'+1}] → A` be a curve family with base `ℂ^{m'+1}` (coordinates `x₁, …`),
and let `δ ∈ ℂ[x₁, …, x_{m'+1}]`. `restrIdeal G' δ` is the ideal `(G' δ)` of `A`, with `δ` read in
the base variables. It is the ideal of the restricted family over `{δ = 0}`.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {A : Type} [CommRing A] [Algebra ℂ A] {m' : ℕ}

variable (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

/-- The ideal of the restricted family `σ⁻¹{δ = 0}`. -/
abbrev restrIdeal : Ideal A := Ideal.span {G' (rename Fin.succ δ)}

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

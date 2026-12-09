/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.Restriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The radical of the restricted ideal

For a curve family `G' : ℂ[x₀, x₁, y] → A` and `δ ∈ ℂ[x₁, y]`, `restrRad G' δ` is the radical
`√(G' δ)` of `restrIdeal G' δ`.
-/

noncomputable section

open MvPolynomial Topology

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A)
  (δ : MvPolynomial (Fin (m' + 1)) ℂ)

/-- The radical of the restricted ideal. -/
abbrev restrRad : Ideal A := (restrIdeal G' δ).radical

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

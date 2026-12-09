module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalized chains with constant coefficients

`constChains Y M` is the normalized chain complex `Y.normalizedChainComplex M` of a simplicial set
`Y` with constant coefficients `M` (in degree `a`, `⨁_{σ ∈ Y_a^nd} M`).
-/

open CategoryTheory Limits AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

variable {R : Type u} [CommRing R]

/-- Normalized chains of `Y` with constant coefficients `M`. -/
abbrev constChains (Y : SSet.{u}) (M : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  Y.normalizedChainComplex M

end StableAdams.ArithmeticFractureSquare.SerreSS

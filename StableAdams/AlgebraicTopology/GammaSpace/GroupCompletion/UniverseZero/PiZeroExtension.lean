module

public import StableAdams.AlgebraicTopology.GammaSpace.Special
public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extension of homomorphisms along the unit `π₀ A(𝟏) → π₀ G_A^s(𝟏)`

Existence half of `unitPi0Hom_groupCompletion`: `unitPi0Hom_extend`.
-/

open CategoryTheory Limits Opposite Simplicial Finset

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
  PtSSet StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

/-! ### The discrete Γ-space `H(G)` of an abelian group -/

section HM

variable (G : Type) [CommGroup G]

/-- The discrete Γ-space `H(G)`, `𝐧 ↦ Gⁿ`. -/
abbrev HM : GammaSpace.{0} := MonoidGamma.gammaSpace (Additive G)

end HM

/-! ### The Γ-map `A → H(G)` of a homomorphism `π₀ A(𝟏) →* G` -/

section ToHM

variable {G : Type} [CommGroup G] (A : SpecialGamma.{0}) (f : (lev A 1).π₀ →* G)

/-- The underlying simplicial set of `A(S)`. -/
abbrev L (S : FinPt) : SSet.{0} := toSSet.obj (A.obj.obj.obj S)

end ToHM

/-! ### Existence half of `unitPi0Hom_groupCompletion` -/

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

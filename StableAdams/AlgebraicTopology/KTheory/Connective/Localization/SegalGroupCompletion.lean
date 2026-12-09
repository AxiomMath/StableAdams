module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Special
public import StableAdams.AlgebraicTopology.GammaSpace.Special
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `𝒫_p`-localized `KGeom` as a special Γ-space

`KLocS p` and `KGeomS`: the componentwise `𝒫_p`-localization of `KGeom` (special by
`isSpecial_KLoc_pU`) and `KGeom` itself (`KGeom_isSpecial`), as objects of the special model
`SpecialGamma`.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

/-- The `𝒫_p`-localized `KGeom` as a special Γ-space. -/
abbrev KLocS : SpecialGamma.{0} := ⟨KLoc (pUFunctor p), isSpecial_KLoc_pU p⟩

/-- `KGeom` as a special Γ-space. -/
abbrev KGeomS : SpecialGamma.{0} := ⟨KGeom, KGeom_isSpecial⟩

end StableAdams.AlgebraicPermutativeCategories.RankLocal

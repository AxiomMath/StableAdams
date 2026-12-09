module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rank
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The spectrum of the localization, its rank, and the spectrum-level unit

`sku := sGamma.nabla`, `skuToHZ := ∇(sRank) : sku ⟶ Hℤ`, `sUnitSpec := ∇(unitΓ) : kuGeom ⟶ sku`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- **The spectrum of the localization.** -/
abbrev sku : Spectrum.{0} := sGamma.nabla

/-- **The rank of the localization spectrum** `∇(sRank) : sku ⟶ Hℤ`. -/
abbrev skuToHZ : sku ⟶ KGeom.HZ := GammaSpace.nablaMap sRank

/-- **The spectrum-level strict unit** `∇(unitΓ) : kuGeom ⟶ sku`. -/
abbrev sUnitSpec : kuGeom ⟶ sku := GammaSpace.nablaMap unitΓ

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

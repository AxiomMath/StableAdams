module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionStable
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.StableEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived consequences of the stable equivalence `sUnitSpec : kuGeom ⟶ sku`

Starting from `sUnitSpec_isStableWeakEquivalence`, with the literal `sUnitSpec = ∇(unitΓ)`:

* **`isIso_stableHomotopyGroupMap_sUnitSpec`**: `π_q(sUnitSpec)` is an isomorphism for every integer
  `q` (the stable equivalence read degree by degree); `stableGroupIso q` is the resulting
  isomorphism `π_q kuGeom ≅ π_q sku`;
* `isIso_hoQ_sUnitSpec`: `hoQ` sends `sUnitSpec` to an isomorphism of `Ho(Spe)`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
  StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- **The unit is an isomorphism on `π_q` for every integer `q`.** -/
theorem isIso_stableHomotopyGroupMap_sUnitSpec (q : ℤ) : IsIso (Spectrum.stableHomotopyGroupMap sUnitSpec q) :=
  sUnitSpec_isStableWeakEquivalence q

/-- The isomorphism `π_q kuGeom ≅ π_q sku` induced by the actual unit. -/
def stableGroupIso (q : ℤ) : kuGeom.stableHomotopyGroup q ≅ sku.stableHomotopyGroup q :=
  @asIso _ _ _ _ (Spectrum.stableHomotopyGroupMap sUnitSpec q) (isIso_stableHomotopyGroupMap_sUnitSpec q)

theorem stableGroupIso_hom (q : ℤ) : (stableGroupIso q).hom = Spectrum.stableHomotopyGroupMap sUnitSpec q := rfl

instance isIso_hoQ_sUnitSpec : IsIso (hoQ.map sUnitSpec) :=
  Localization.inverts hoQ RelativeCategoryHammocks.stableWeakEquivalences sUnitSpec sUnitSpec_isStableWeakEquivalence

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

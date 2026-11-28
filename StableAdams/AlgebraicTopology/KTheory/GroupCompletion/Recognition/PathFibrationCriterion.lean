module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PositiveLevels
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.Reduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level one suffices for the unit `sUnitSpec : kuGeom ⟶ sku`

* **`sUnitSpec_stable_iff_one`**: the literal `sUnitSpec = GammaSpace.nablaMap unitΓ` is a stable
  weak equivalence iff its level-one component is a weak equivalence of simplicial sets.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalPath StableAdams.GammaSpaceHomotopyTheory.Bisimplicial PathFib Levels

/-- **Level one suffices for the actual unit.** -/
theorem sUnitSpec_stable_iff_one :
    Spectrum.IsStableWeakEquivalence sUnitSpec ↔
      SSetW.IsWeakEquivalence (PtSSet.toSSet.map (sUnitSpec.f 1)) :=
  ⟨fun h => (sUnitSpec_stable_iff_pos.1 h) 1 le_rfl,
    nabla_stable_weak_of_one KGeom_isSpecial sGamma_isSpecial unitΓ⟩

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

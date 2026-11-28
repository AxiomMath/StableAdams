module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GeneralLinear
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.UnitaryInclusionFiberwise
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PreservesWeakEquivalences
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localized unitary comparison is a level weak equivalence of spectra

**`klToBlSpec_isLevelWeak`**: when `L` preserves weak equivalences, the localized unitary comparison
`klToBlSpec L : kuLoc L ⟶ buLoc L` is a level weak equivalence of spectra (`klToBl_levelWeak`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable {L : SSet.{0} ⥤ SSet.{0}}
  (hW : ∀ {F G : SSet.{0}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f))

include hW in
/-- **The localized unitary comparison is a level weak equivalence of spectra.** -/
theorem klToBlSpec_isLevelWeak : Spectrum.IsLevelWeakEquivalence (klToBlSpec L) :=
  StableAdams.SegalSpectrumWeakEquivalence.nablaLevelwise _ (klToBl_levelWeak hW)

end StableAdams.AlgebraicPermutativeCategories.RankLocal

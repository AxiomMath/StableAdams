module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.PiZeroUniversalProperty
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LoopProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.LocalizedTwoSphere.PositiveBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev edge (f : M X k) := selfEqRankMonoidBarPiOneEquiv X k (ZerothHomotopy.mk f)

theorem selfEqRankMonoidBarPiOneEquiv_labelProduct (f g : M X k) :
    edge X k (f*g) = edge X k g * edge X k f := by
  let E := hgFG (rfl : positiveBasepoint (M X k) kcont_mul_seq = _)
  apply E.injective
  refine Eq.trans ?_ (E.map_mul _ _).symm
  simp only [edge, selfEqRankMonoidBarPiOneEquiv_mk, E]
  exact CategoryTheory.End.ext (Quotient.sound (selfEqRankMonoidRealLoop_labelProduct X k f g).symm)

end StableAdams.EvenPicardSpectrum

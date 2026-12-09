module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SelfMapOfRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

local notation "v₀" => SimplexCategory.δ (n := 0) 1
local notation "v₁" => SimplexCategory.δ (n := 0) 0

abbrev nativeRankOneSingular := PtTop.sing (commonRealPointed X 0)

abbrev nativeRankOneInitial :=
  maySingularPowerOperatorOfSimplex X v₀ [1] (ContinuousMap.const (simplexParameter 1) 1)

abbrev nativeRankOneTerminal (a : SM X 1) :=
  maySingularPowerOperatorOfSimplex X v₁ [1] (ContinuousMap.const (simplexParameter 1) a)

abbrev nativeRankOneEvaluation :=
  asCofSpectrumMap (cotensorAtVertex (𝟙 ⦋0⦌) (nativeRankOneSingular X))

abbrev nativeRankOneSuspendedLabel (a : SM X 1) :=
  asCofSpectrumMap (PtTop.singMap (nativeConstantLabelAtPoint X (n := 0) a))

end StableAdams.EvenPicardSpectrum.MayRectification

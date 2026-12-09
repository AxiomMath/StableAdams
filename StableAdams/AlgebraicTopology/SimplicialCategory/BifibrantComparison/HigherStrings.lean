module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrismOrdinalMaps
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strings of bifibrant objects in the comparison categories

For a simplicial model category `M` and a string `X : Fin (n + 1) → 𝓜_cf` of bifibrant objects,
`xU X`, `xD X`, `xC X` and `xQ X` are the same string regarded in `ULiftEnr 𝓜_cf`,
`Q D(𝓜_cf, W)`, `Q H(𝓜_cf, W)` and `Q H(M, W)` respectively, and `AQa X` applies `Q a` to every
arrow of the string.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace
  StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.SectionedFibrationClassification.StrPrism
  StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.Binerve

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]

section Strings

variable {n : ℕ} (X : Fin (n + 1) → McfS M)

/-- The string in `ULiftEnr 𝓜_cf`. -/
abbrev xU : Fin (n + 1) → UF M := fun i => ForgetEnrichment.of _ (X i)
/-- The string in `Q D(𝓜_cf, W)`. -/
abbrev xD : Fin (n + 1) → QCat (DF M) := fun i => (qaF M).obj (X i)
/-- The string in `Q H(𝓜_cf, W)`. -/
abbrev xC : Fin (n + 1) → QCat (HC M) := fun i => (X i : QCat (HC M))
/-- The string in `Q H(M, W)`. -/
abbrev xQ : Fin (n + 1) → QCat (HM M) := fun i => ((X i).obj : QCat (HM M))

/-- `Q a` on every arrow. -/
abbrev AQa : AStr (xC X) ⟶ AStr (xD X) := AMap (qaF M) (xC X)

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] (D : SimplicialModelFunctionComplex.SimplicialModelData M)

end Strings

end StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings

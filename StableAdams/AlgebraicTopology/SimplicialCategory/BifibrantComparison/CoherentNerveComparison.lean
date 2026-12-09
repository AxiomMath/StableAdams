module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.SimplicialComparison
public import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLift
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison map `Ψ_cf`

`PsiCf D : N_hc 𝓜_cf ⟶ L` is the map `Ψ = PsiD D` precomposed with the identification
`N_hc 𝓜_cf ≅ N_hc(ULift 𝓜_cf)` (`CoherentNerveUniverseLift.ulNerveIso`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace
  StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.Binerve
  StableAdams.SectionedFibrationClassification.FunComplex SSet StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.SectionedFibrationClassification.CET

/-! ### Isomorphisms -/

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

/-- **`Ψ_cf : N_hc 𝓜_cf ⟶ L`**: `Ψ` precomposed with the identification
`N_hc 𝓜_cf ≅ N_hc(ULift 𝓜_cf)`. -/
def PsiCf (D : SimplicialModelFunctionComplex.SimplicialModelData M) :
    SimplicialNerve (McfS M) ⟶ hcNerve.{u + 1, u + 1} (QCat (HM M)) :=
  (CoherentNerveUniverseLift.ulNerveIso.{u, u + 1} (McfS M)).inv ≫ PsiD D

end StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

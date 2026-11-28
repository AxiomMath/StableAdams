module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrame
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

attribute [-instance] CategoryTheory.catToReflQuiver

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace StableAdams.PointedCircleIntervalQuotient

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.SimplicialModelData

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ModLim
  StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SmashingLocalization


theorem vI_zero : vI 0 = SSet.stdSimplex.map d1 := by
  ext n x
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  exact (δ1_apply _).symm

theorem vI_one : vI 1 = SSet.stdSimplex.map d0 := by
  ext n x
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  exact (δ0_apply _).symm

variable (K : SymmetricSpectrum) [MonObj K] [IsCommMonObj K]
attribute [local instance] symSimplicial stableModelStructure modModel

end StableAdams.PointedCircleIntervalQuotient

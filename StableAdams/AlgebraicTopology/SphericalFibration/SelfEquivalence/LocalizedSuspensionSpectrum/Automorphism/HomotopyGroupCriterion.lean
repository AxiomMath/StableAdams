module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
public import Mathlib.Basic.Opposite
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective

@[expose] public section

open CategoryTheory Opposite Simplicial Topology MonoidalCategory SimplicialCategory
open HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private lower unitPt label_unit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private weakGroups eps eps_unit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
open private test test_comp_left test_based post from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
attribute [local instance] symSimplicial

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev factor (p m : ℕ) :=
  (SSet.toTop.map (nativePositiveCentralEnrichedEndAutFactor X p m)).hom

private theorem ambient_test (p m j : ℕ) :
    Function.Bijective (nativePositiveCentralEnrichedHomotopyMap X p m j) ↔
      test j (lower (nativePositiveCentralEnrichedSingMap X p m)) (unitPt X m) := by
  let C := (weakGroups (eps X (m+1)) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit _)
    (eps_unit X (m+1)) j).symm
  exact (Function.Bijective.of_comp_iff _ C.bijective).trans (test_based j _ (label_unit X p m))

end StableAdams.EvenPicardSpectrum.MayRectification

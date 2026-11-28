module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

namespace StableAdams.EvenPicardSpectrum.MayRectification
open private rawLabel from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
open private mayVertexLabelMap nativeFamilyAtVertex_weak from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem nativePositiveCentralLabel_levelW
    (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
    (p m : ℕ) (a : SM X (m+1)) : levelW ((LcFun p).map (rawLabel X a)) := by
  let g := ContinuousMap.const (simplexParameter 0) a
  have he : mayVertexLabelMap (𝟙 ⦋0⦌) g = nativeConstantLabelAtPoint X a := by
    ext z
    rfl
  have hw := nativeFamilyAtVertex_weak (X := X) (𝟙 ⦋0⦌) g
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map (PtTop.singMap (mayVertexLabelMap (𝟙 ⦋0⦌) g))) at hw
  rw [he] at hw
  exact LcFun_map_levelW p (rawLabel X a) (levelW_le_WJp p _ (freeMap_levelW_of_weak 0 _ hw))

end StableAdams.EvenPicardSpectrum.MayRectification

module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.MappingSpacePostcomposition
import StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionCounitSource
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedMappingSpace.DegreewiseEvaluation
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionSourceHomeomorph
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.TopologicalFactorization

@[expose] public section

open CategoryTheory MonoidalClosed Topology Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.PointedSingularMapping

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev W := nativePositivePointedCGWH (X p) m
private abbrev A := PtTop.sing (commonRealPointed (X p) m)
private abbrev U := PointedSSet.fromSimplicialPointed.{0}
private abbrev E := (Lfree 0).obj (A p m)

set_option backward.isDefEq.respectTransparency false in
theorem originalMayCentralHigher_bijective_of_free_WJp
    (j : ℕ) (hr : j+3 ≤ 2*(m+1))
    (hf : WJp p ((Lfree 0).map (originalPositiveIntegralSimplicialUnit p m))) :
    Function.Bijective (nativePositiveCentralEnrichedHomotopyMap (X p) p m j) := by
  let g := positiveFreeZeroCentralUnit p (A p m)
  let Z := StableAdams.SmashingLocalization.Lc p (E p m)
  let B := (Rlev 0).obj Z
  let : SSet.KanComplex (PtSSet.toSSet.obj B) := kanComplex_of_isLevelKan
    ((rlp_genJ_terminal_iff_omega Z).1 (rlp_J_of_rlp_Jp p (central_unit_reflection p (E p m)).2.2.1)).1 0
  let : SSet.KanComplex (PtSSet.toSSet.obj (A p m)) := kanComplex_sing _
  let x := nativePositiveIdentityMappingPoint (X p) m
  apply (nativePositiveCentralEnrichedHomotopyMap_bijective_iff_levelZeroPost (X p) p m j).mpr
  apply (nativeMayMapObjEvaluation_post_iff (A p m) g j x).mpr
  let h := nativePointedRealMap (U.map g)
  let w := W p m
  let : T2Space w := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space _
  let : CWComplex (Set.univ : Set w) := RealizationCW.instCWComplex _
  have hp : ∀ f, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (postStar.{0} w.pt (realObj (U.obj (A p m))).pt (PtCGWH.Hom.toFun h)) (x := f) rfl) := by
    have base_eq : (realObj (U.obj (A p m))).pt = (rp (A p m)).pt :=
      (RealizedSmashPower.realBase_eq_simplex (A p m)).symm
    rw [base_eq]
    have ht := (nativeMaySmallSourcePost_bijective_at (smallPowerTensorHomeo (X p) m) (rpt (X p) (m+1))
      (rp (A p m)).pt (originalPositiveCentralRealMap p m).f (j+1)).mp
      (originalPositiveCentralMappingPost_bijective_of_free_WJp p m j hr hf)
    rw [smallPowerTensorHomeo_point] at ht
    exact ht
  have ht := nativeMayCounitDomainPost_of_postStar w h (j+1) hp (nativeMayMapObjEvaluation (A p m) (A p m) x)
  convert ht using 1
  funext a
  induction a using Quotient.inductionOn with | h t => rfl

private abbrev induced {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    (j : ℕ) (g : C(T,U)) (b : T) := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) g (x := b) rfl

open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal SimplicialCategory
open private freeChart freeFamily post test_comp_left test_based from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
open private lower lower_post pre unitPt label_unit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private weakGroups eps eps_unit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
attribute [local instance] symSimplicial

section EnrichedSquare
variable (Y : PtSSet.{1}) [∀ i : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj Y).obj i)]
private abbrev freeSpectrum (m : ℕ) := (Lfree 0).obj (PtTop.sing (commonRealPointed Y m))
private abbrev mixedIso (p m : ℕ) := nativeMixedLevelZeroMappingIso (PtTop.sing (commonRealPointed Y m))
  (StableAdams.SmashingLocalization.Lc p (freeSpectrum Y m))
private abbrev targetMap (p m : ℕ) := (SSet.toTop.map (mixedIso Y p m).hom).hom.comp (pre Y p m)
private abbrev labelMap (p m : ℕ) := lower (nativePositiveCentralEnrichedSingMap Y p m)

end EnrichedSquare

end StableAdams.EvenPicardSpectrum.MayRectification

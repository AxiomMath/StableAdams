module

import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LocalizationUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.SphereUnitBijective
import StableAdams.Topology.Homotopy.PointedMappingSpace.PostcompositionLocalizedSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.PLocalLevelZero
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ArithmeticFractureSquare.SphereDegree
open TauCeti
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "A" => PtTop.sing (commonRealPointed X m)

def originalPositiveCentralRealMap := rmap (positiveFreeZeroCentralUnit p A)

private abbrev rankPower := StableAdams.SectionedFibrationClassification.SmashPow.FX (smallPointed X) (m+1)

open StableAdams.SegalSphereSpectrum.SphereCells StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

theorem originalPositiveCentralMappingPost_bijective_of_free_WJp
    (j : ℕ) (hr : j+3 ≤ 2*(m+1))
    (hf : WJp p ((Lfree 0).map (originalPositiveIntegralSimplicialUnit p m)))
    (f : MapStar.{1} (rpt X (m+1)) (rp A).pt) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (postStar.{1} (rpt X (m+1)) (rp A).pt (originalPositiveCentralRealMap p m).f) (x := f) rfl) := by
  let g := originalPositiveCentralRealMap p m
  apply originalMayPositiveMappingPost_bijective_at p m (rp A).pt g.f
    (originalPositiveCentralSource_localHigh p m)
  · rw [g.map_pt]
    exact centralLevelZero_localHigh p _
  · have h := originalPositiveCentralUnit_bijective_of_free_WJp p m (2*m+(j+1)) (by omega) hf
    have eqn : 2*(m+1)+(j+1) = (2*m+(j+1))+2 := by omega
    rw [eqn]
    apply StrictLocalizationHomotopy.bijective_sffc01_of_bijective_map g.f g.map_pt
    convert h using 1
    funext x
    induction x using Quotient.inductionOn with | h a => exact rfl

end StableAdams.EvenPicardSpectrum.MayRectification

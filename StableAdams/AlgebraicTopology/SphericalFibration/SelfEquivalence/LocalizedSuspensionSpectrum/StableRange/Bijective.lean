module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.IntegralSphereUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.BijectiveOfSphereUnit
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification.CBar
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]

theorem originalMayCentralHigher_bijective (m j : ℕ) (hr : j+3 ≤ 2*(m+1)) :
    Function.Bijective (nativePositiveCentralEnrichedHomotopyMap (singularLocalTwoSphere p) p m j) :=
  originalMayCentralHigher_bijective_of_free_WJp p m j hr (originalPositiveIntegralSimplicialUnit_free_WJp p m)

end StableAdams.EvenPicardSpectrum.MayRectification

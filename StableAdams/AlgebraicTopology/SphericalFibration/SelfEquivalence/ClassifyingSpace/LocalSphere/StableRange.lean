module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.HigherStabilization
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.StableRangeBijective
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.SectionedFibrationClassification.CBar
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m j : ℕ)

theorem originalMayPositiveBarPiStep_bijective_in_range (hr : j+1+2 ≤ 2*(m+1)) :
    Function.Bijective (originalMayPositiveBarPiStep p m j) :=
  originalMayPositiveBarPiStep_bijective_of_smashPi p m j
    (originalMayPositiveSmashPi_shift_bijective_in_range p m j hr)

end StableAdams.EvenPicardSpectrum.MayRectification

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceHomotopyGroups
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FiniteHomotopyTests
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.LoopOfUnitScalar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]

/-- The stable right comparison follows from finitely many higher label tests in each degree. -/
theorem rectifiedMayToEvenPicard_weak_of_finiteHigherLabelTests
    (higher : ∀ q : ℕ, ∀ j ≤ q+1,
      Function.Bijective (originalMayCoreHomotopyOfLabel p ((q+3)/2+1) j)) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  rectifiedMayToEvenPicard_weak_of_finiteLabelTests p (originalMayCoreLoopOfUnit_bijective p 0)
    (fun q => originalMayCoreLoopOfUnit_bijective p ((q+3)/2)) higher

end StableAdams.EvenPicardSpectrum.MayRectification

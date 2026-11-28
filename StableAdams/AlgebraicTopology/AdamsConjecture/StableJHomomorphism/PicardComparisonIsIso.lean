module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.EvenPicardSpectrum.MayRectification

namespace StableAdams.PLocalStableAdamsConjecture

/-- The exact May roof is an isomorphism once its right leg is recognized as
a stable weak equivalence. -/
theorem placMayRoof_isIso_of_rightWeak (p : ℕ) [Fact p.Prime]
    (hRight : Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p)) :
    IsIso (mayToEvenPicardHo p) := by
  let h : IsIso (stableQ.map (rectifiedMayToEvenPicard p)) :=
    Localization.inverts stableQ RelativeCategoryHammocks.stableWeakEquivalences _ hRight
  unfold mayToEvenPicardHo roofMap
  infer_instance

/-- The May comparison used by the named maps of Theorem 5.12 is an isomorphism in the
stable homotopy category. -/
theorem placMayRoof_isIso (p : ℕ) [Fact p.Prime] : IsIso (mayToEvenPicardHo p) :=
  placMayRoof_isIso_of_rightWeak p (rectifiedMayToEvenPicard_weak p)

end StableAdams.PLocalStableAdamsConjecture

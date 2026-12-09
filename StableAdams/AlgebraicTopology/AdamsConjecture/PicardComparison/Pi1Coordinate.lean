module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparisonIsIso
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.StableFundamentalGroup
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option maxRecDepth 4096

variable (p : ℕ) [Fact p.Prime]

/-- The unit coordinate on the original spectrified May model, read through
its checked comparison with the even Picard spectrum. -/
def mayZeroSectionSpectrumQCoordEquiv :
    (mayZeroSectionSpectrum p).stableHomotopyGroup 1 ≃+ Additive (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ := by
  letI := placMayRoof_isIso p
  let roof := asIso (mayToEvenPicardHo p)
  let group := ((stableGroupHoFac 1).app (mayZeroSectionSpectrum p)).symm ≪≫
    (stableGroupHo 1).mapIso roof ≪≫ (stableGroupHoFac 1).app (evenPicardSpectrum p)
  exact group.addCommGroupIsoToAddEquiv.trans (placEvenStableQCoordEquiv p)

theorem mayZeroSectionSpectrumQCoordEquiv_apply (a : (mayZeroSectionSpectrum p).stableHomotopyGroup 1) :
    mayZeroSectionSpectrumQCoordEquiv p a =
      placEvenStableQCoordEquiv p (stableHomotopyGroupHoMap 1 (mayToEvenPicardHo p) a) := rfl

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

end StableAdams.PLocalStableAdamsConjecture

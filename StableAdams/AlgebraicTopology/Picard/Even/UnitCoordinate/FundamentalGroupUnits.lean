module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.StableFundamentalGroup
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaSpectrumEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable (p : ℕ) [Fact p.Prime]

def placEvenPicardPointUnitEquiv (x : SSet.toTop.obj (StableAdams.EvenPicardSpectrum.evenPicardSpace p)) :
    FundamentalGroup _ x ≃* (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  (traceEquiv (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p).1 x).trans (placEvenStableQCoordEquiv p).toMultiplicativeLeft

end StableAdams.PLocalStableAdamsConjecture

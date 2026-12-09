module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

abbrev ptCotensor (L : SSet.{u}) (A : PtSSet.{u}) := mapObj (plus.obj L) A

end StableAdams.EvenPicardSpectrum.MayRectification

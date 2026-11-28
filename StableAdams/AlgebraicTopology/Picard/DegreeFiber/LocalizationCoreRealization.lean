module

public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCore
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite SSet StableAdams.McDuffSegalGroupCompletion StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem degreeFiberToLocalizationCore_real_bijective (p : ℕ) [Fact p.Prime] (d : ℤ)
    (x : (originalPicardCoreDegreeFiber p d) _⦋0⦌) (n : ℕ) :
    Function.Bijective (realVertexMapPi (degreeFiberToLocalizationCore p d) x (n+2)) :=
  (realVertexMapPi_bijective_iff _ _ _).mpr (degreeFiberToLocalizationCore_mapπ_bijective p d x n)

end StableAdams.EvenPicardSpectrum.MayRectification

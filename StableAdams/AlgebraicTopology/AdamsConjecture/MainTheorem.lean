module

public import StableAdams.AlgebraicTopology.AdamsConjecture.Statement
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorReduction
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.GeneratorImage
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- **The `p`-local stable Adams conjecture** (Kitchloo, Theorem 5.12). -/
theorem stableAdamsConjecture : StableAdamsConjecture := by
  intro p q _ _ hpq
  apply (plac_target_iff_namedOrbit_coordinate p q hpq).2
  simpa only [placEvenStableQCoordEquiv_apply] using
    homotopyOrbitJ_positive_fromOriginalRankOneSquare p q hpq

/-- The objects named in the theorem: the target of `stableJ` is the even Picard spectrum, and `ψ^q`
acts on `π_{2n}(ku_(p))` by `q^n`. -/
theorem namedObjects : NamedObjects := fun p q _ _ hpq ↦ namedObjectsFor p q hpq

end StableAdams.PLocalStableAdamsConjecture

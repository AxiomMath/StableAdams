module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveStableHomotopy
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PositiveStableHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive stable homotopy groups of the natural-number spectrum vanish

`isZero_stableHomotopyGroup_HN_of_pos`: `π_q(HN) = 0` for every `q > 0`. The spectrum map
`natToIntSpec : HN → Hℤ` induced by the ordinary group completion `ℕ → ℤ` is an isomorphism on
stable homotopy groups in positive degrees
(`isIso_stableHomotopyGroupMap_natToIntSpec_of_pos`), and the positive stable homotopy groups of
`Hℤ` vanish (`isZero_stableHomotopyGroup_HZ_of_pos`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum PtSSet

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The positive stable homotopy groups of `HN` vanish.** -/
theorem isZero_stableHomotopyGroup_HN_of_pos (q : ℤ) (hq : 0 < q) : IsZero (HN.stableHomotopyGroup q) :=
  (isZero_stableHomotopyGroup_HZ_of_pos q hq).of_iso (@asIso _ _ _ _ (stableHomotopyGroupMap natToIntSpec q)
    (isIso_stableHomotopyGroupMap_natToIntSpec_of_pos q hq))

end StableAdams.ConnectiveComplexKTheory.HZ

module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyDirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable classifier is path connected

**`pathConnectedSpace_BUst`**: `BU_st` is path connected (transport of `joined_telFibre` along the
component homeomorphism `Tel_0 ≃ₜ BU_st`).
-/

noncomputable section

open CategoryTheory Limits Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom

instance pathConnectedSpace_BUst : PathConnectedSpace BUst where
  nonempty := ⟨fibreStableHomeo 0 ⟨vrankPtT 0, vrank_vrankPtT 0⟩⟩
  joined x y := by
    have h := joined_telFibre ((fibreStableHomeo 0).symm x) ((fibreStableHomeo 0).symm y)
    simpa using h.map (fibreStableHomeo 0).continuous

end StableAdams.ConnectiveComplexKTheory.KGeom

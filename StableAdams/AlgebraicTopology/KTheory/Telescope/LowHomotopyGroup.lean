module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyDirectSum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of the telescope and its components `BU_st`

* `ofStable_toStable`: every point `x` of `Tel` is `ofStableC (vrankC x) (toStable x)`, the image of
  `toStable x` under the inclusion of the component of its virtual rank (`fibreStableHomeo`).
-/

noncomputable section

open Set Function Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- Every point of the telescope is in the image of its component inclusion. -/
theorem ofStable_toStable (x : Tel) : ofStableC (vrankC x) (toStable x) = x :=
  congrArg Subtype.val ((fibreStableHomeo (vrankC x)).symm_apply_apply ⟨x, rfl⟩)

end StableAdams.ConnectiveComplexKTheory.KGeom

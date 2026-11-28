module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.CGWH
import StableAdams.Topology.Category.CGWH.Colimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# All small limits and colimits in CGWH
-/

universe u

open CategoryTheory Limits

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

/-- **`CGWH` has all small limits**, created by the inclusion into compactly generated spaces. -/
instance hasLimitsOfSize_CGWH : HasLimitsOfSize.{u, u} CGWH.{u} :=
  ⟨fun _ _ => inferInstance⟩

/-- **`CGWH` has all small colimits** (re-export of `StableAdams.GammaSpaceHomotopyTheory.TopModel.hasColimitsOfSize`). -/
instance hasColimitsOfSize_CGWH : HasColimitsOfSize.{u, u} CGWH.{u} :=
  StableAdams.GammaSpaceHomotopyTheory.TopModel.hasColimitsOfSize

/-- **The inclusion `CGWH ⥤ CompactlyGenerated` preserves all small limits.** -/
instance preservesLimitsOfSize_ι : PreservesLimitsOfSize.{u, u} weakHausdorff.{u}.ι :=
  ⟨fun {_} _ => inferInstance⟩

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization

module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Category
import StableAdams.Topology.CWComplex.Whitehead.MappingCylinderDeformation
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CWType
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences of simplicial sets realize to homotopy equivalences

* **`realized_heq`**: a weak equivalence of simplicial sets realizes to a homotopy equivalence
  (`whitehead_cwType`, `hasCWType_toTop`, `isCubicalWeakEquivalence_toTop_map`);
* `legL : B_sing 𝒯fr ⟶ B_sing S⁻¹𝒰`, the left leg of the level-one zigzag, and
  `telCounit : |Sing T| → T`, the realization counit of the telescope.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open scoped unitInterval Topology

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- **A weak equivalence of simplicial sets realizes to a homotopy equivalence.** -/
theorem realized_heq {A B : SSet.{0}} (f : A ⟶ B) (hf : SSetW.IsWeakEquivalence f) :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj A) (SSet.toTop.obj B), e.toFun = (SSet.toTop.map f).hom :=
  StableAdams.ArithmeticFractureSquare.BasedHomotopyInvariance.whitehead_cwType (StableAdams.GammaSpaceHomotopyTheory.RealizationCWType.hasCWType_toTop A)
    (StableAdams.GammaSpaceHomotopyTheory.RealizationCWType.hasCWType_toTop B) _ (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map f hf)

/-- The left leg of the level-one zigzag. -/
abbrev legL : frCat.singNerve ⟶ sContPermCat.toContArrowCat.singNerve := (frForget.comp telValF).singNerveMap

/-- The counit `|Sing T| → T`. -/
abbrev telCounit : C(SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Tel)), Tel) :=
  (sSetTopAdj.counit.app (TopCat.of Tel)).hom

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

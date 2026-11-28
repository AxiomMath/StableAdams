module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusion
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToGrassmannian
public import StableAdams.Topology.Grassmannian.DirectSum.SingularCommutativity
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.ZigzagHomotopyEquivalence
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
public import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.Pi2TorsionFree
public import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.PolarDeformationRetraction CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

/-- Comparison through the frame-action span and the unitary inclusion. -/
def placMatrixBarToGrassmannian (m : ℕ) :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (singBar (MatrixUnits m))) (SSet.toTop.obj (SG m)) :=
  (((ClassicalAdams.Stable.realized_heq _ (isWeakEquivalence_unitaryBarComparison m)).choose.symm).trans
    ((ClassicalAdams.Stable.realized_heq _ (classifyingComparison m).1).choose.symm)).trans
    ((ClassicalAdams.Stable.realized_heq _ (classifyingComparison m).2).choose)

theorem placMatrixBar_piTwo_torsionFree (m : ℕ) (hm : 1 ≤ m)
    (x : SSet.toTop.obj (singBar (MatrixUnits m))) (s : ℤ) (hs : s ≠ 0)
    (v : Additive (HomotopyGroup (Fin 2) _ x)) (hv : s • v = 0) : v = 0 := by
  let e := (Serre.homotopyEquivHomotopyGroupMulEquiv (placMatrixBarToGrassmannian m) x 2).toAdditive
  apply e.injective
  rw [map_zero]
  apply placGrassmannianStage_piTwo_torsionFree m hm _ s hs
  rw [← map_zsmul, hv, map_zero]

end StableAdams.PLocalStableAdamsConjecture

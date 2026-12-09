module

public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Circle.WindingNumber
public import StableAdams.Topology.Algebra.UnitaryGroup.Determinant
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.SizeOne
public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.Classification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional equal-size unitary-loop classification and the actual Bott transition

The one-by-one case uses SU(1) triviality. Every larger matrix size uses the
checked finite SU circle-loop induction, and the chosen S² Bott transition
has determinant winding one.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.UnitaryLoopDeterminantWinding

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

/-- Equal-size unitary loops on the literal Euclidean circle are homotopic
exactly when their determinant windings agree, at every positive matrix size. -/
theorem allUnitaryLoops_homotopic_iff_determinant_winding_eq (n : ℕ)
    (U V : C(CircleOne, UnitaryMatrices (1+n))) :
    U.Homotopic V ↔
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant U)) =
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant V)) := by
  by_cases hn : 1 ≤ n
  · exact SUUnitaryLoopClassification.unitaryLoops_homotopic_iff_determinant_winding_eq
      n hn U V
  · have hzero : n = 0 := by omega
    subst n
    exact unitaryOneLoops_homotopic_iff_determinant_winding_eq U V

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.UnitaryLoopDeterminantWinding

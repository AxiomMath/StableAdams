module

public import StableAdams.Topology.Algebra.UnitaryGroup.DeterminantSection
public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.DeterminantWinding
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Topology.Circle.PowerMapWinding
public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.BottTransition
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional diagonal-power normal forms for finite unitary loops

The direct determinant-winding classification gives a same-size homotopy
normal form at every positive finite matrix size. The selected literal S²
Bott transition specializes to the first power.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryLoopNormalForm

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.UnitaryLoopDeterminantWinding

/-- A finite unitary loop is homotopic in the same matrix size to the
first-entry diagonal loop of its determinant winding. -/
theorem unitaryLoop_homotopic_diagonalPower (n : ℕ)
    (U : C(CircleOne, UnitaryMatrices (1+n))) :
    U.Homotopic (unitaryDiagonalLoop n
      (circleOnePowerLoop
        (ScalarWinding.winding
          (circleOneLoopToComplexCircle (unitaryLoopDeterminant U))))) := by
  apply (allUnitaryLoops_homotopic_iff_determinant_winding_eq n U _).2
  rw [unitaryDiagonalLoop_determinant,
    circleOneLoopToComplexCircle_circleOnePowerLoop,
    ScalarWinding.winding_powerLoop]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryLoopNormalForm

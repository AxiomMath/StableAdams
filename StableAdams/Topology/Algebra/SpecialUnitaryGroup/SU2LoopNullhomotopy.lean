module

public import StableAdams.Topology.Algebra.UnitaryGroup.Determinant
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.UnitaryGroup.Loop.Factorization
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.SU2Sphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nullhomotopy of determinant-one two-by-two finite-unitary loops
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

/-- Equal determinant homotopy classes imply equal two-by-two unitary
matrix-loop homotopy classes, without changing the matrix size. -/
theorem unitaryTwoLoops_homotopic_of_determinants_homotopic
    (U V : C(CircleOne, UnitaryMatrices 2))
    (h : (unitaryLoopDeterminant U).Homotopic
      (unitaryLoopDeterminant V)) :
    U.Homotopic V := by
  letI : SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SU2Sphere.simplyConnectedSpace_su2
  exact unitaryLoops_homotopic_of_determinants_homotopic 1 U V h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

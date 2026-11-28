module

public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Circle.WindingNumber
public import StableAdams.Topology.Algebra.UnitaryGroup.Determinant
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.UnitaryGroup.Loop.DeterminantWinding
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The one-column special unitary group and unitary loop classification

The determinant-one condition forces every complex one-by-one matrix to be
identity. This supplies the size-one endpoint of the finite unitary loop
classification without a higher-dimensional SU assumption.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open Matrix

private theorem specialUnitary_one_eq_one
    (g : Matrix.specialUnitaryGroup (Fin 1) ℂ) : g = 1 := by
  have hdet : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hentry : g.1 (0 : Fin 1) 0 = 1 := by
    simpa only [Matrix.det_unique, Fin.default_eq_zero] using hdet
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j
  simpa using hentry

/-- SU(1) has exactly one element. -/
theorem subsingleton_specialUnitary_one :
    Subsingleton (Matrix.specialUnitaryGroup (Fin 1) ℂ) := by
  constructor
  intro g h
  rw [specialUnitary_one_eq_one g, specialUnitary_one_eq_one h]

/-- SU(1) is simply connected because it has one point. -/
theorem simplyConnectedSpace_specialUnitary_one :
    SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin 1) ℂ) := by
  letI : Subsingleton (Matrix.specialUnitaryGroup (Fin 1) ℂ) :=
    subsingleton_specialUnitary_one
  letI : ContractibleSpace (Matrix.specialUnitaryGroup (Fin 1) ℂ) :=
    inferInstance
  infer_instance

/-- Two U(1) loops on the literal Euclidean circle are homotopic exactly
when their determinant windings agree. -/
theorem unitaryOneLoops_homotopic_iff_determinant_winding_eq
    (U V : C(CircleOne, UnitaryMatrices 1)) :
    U.Homotopic V ↔
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant U)) =
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant V)) := by
  letI : SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin 1) ℂ) :=
    simplyConnectedSpace_specialUnitary_one
  exact unitaryLoops_homotopic_iff_determinant_winding_eq 0 U V

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

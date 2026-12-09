module

public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Circle.PowerMapHomotopy
public import StableAdams.Topology.Algebra.UnitaryGroup.Determinant
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Circle.WindingHomotopyInvariance
import StableAdams.Topology.Algebra.UnitaryGroup.Loop.Factorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal forms and complete determinant-winding classification of unitary loops

The classification remains conditional on simple connectivity of the
corresponding finite special unitary group. Its size-two instance is
unconditional by the checked SU(2)-to-three-sphere homeomorphism.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

/-- View an integer-power loop on the complex circle as a loop on the
literal Euclidean one-sphere. -/
def circleOnePowerLoop (k : ℤ) : C(CircleOne, Circle) :=
  (ScalarWinding.powerLoop k).comp
    ⟨complexCircleToCircleOne.symm, complexCircleToCircleOne.symm.continuous⟩

@[simp] theorem circleOneLoopToComplexCircle_circleOnePowerLoop (k : ℤ) :
    circleOneLoopToComplexCircle (circleOnePowerLoop k) =
      ScalarWinding.powerLoop k := by
  apply ContinuousMap.ext
  intro z
  change (ScalarWinding.powerLoop k)
      (complexCircleToCircleOne.symm (complexCircleToCircleOne z)) =
    (ScalarWinding.powerLoop k) z
  rw [complexCircleToCircleOne.symm_apply_apply]

/-- Conditional complete classification: two equal-size finite-unitary
loops are homotopic exactly when their determinant windings agree. -/
theorem unitaryLoops_homotopic_iff_determinant_winding_eq
    (n : ℕ)
    [SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)]
    (U V : C(CircleOne, UnitaryMatrices (1 + n))) :
    U.Homotopic V ↔
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant U)) =
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant V)) := by
  constructor
  · intro h
    have hd : (unitaryLoopDeterminant U).Homotopic
        (unitaryLoopDeterminant V) :=
      (ContinuousMap.Homotopic.refl (unitaryDeterminant (1 + n))).comp h
    have hc := hd.comp
      (ContinuousMap.Homotopic.refl
        (⟨complexCircleToCircleOne, complexCircleToCircleOne.continuous⟩ :
          C(Circle, CircleOne)))
    exact ScalarWinding.winding_eq_of_homotopic hc
  · exact unitaryLoops_homotopic_of_determinant_winding_eq n U V

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

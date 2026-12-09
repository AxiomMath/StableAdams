module

public import StableAdams.Topology.Circle.EuclideanSphere
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Circle.SimplyConnectedTarget
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Literal Euclidean one-sphere maps into simply connected targets
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

private def circleOneToComplexCircle : C(CircleOne, Circle) :=
  ⟨complexCircleToCircleOne.symm, complexCircleToCircleOne.symm.continuous⟩

/-- Every map from the exact Euclidean one-sphere into a simply connected
space is homotopic to any constant map. -/
theorem circleOneMap_homotopic_anyConst_of_simplyConnected
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (f : C(CircleOne, Y)) (y : Y) :
    f.Homotopic (ContinuousMap.const CircleOne y) := by
  let f' : C(Circle, Y) := circleOneLoopToComplexCircle f
  have h : f'.Homotopic (ContinuousMap.const Circle y) :=
    circleMap_homotopic_anyConst_of_simplyConnected f' y
  have h' := h.comp (ContinuousMap.Homotopic.refl circleOneToComplexCircle)
  have hleft : f'.comp circleOneToComplexCircle = f := by
    ext x
    change f (complexCircleToCircleOne
      (complexCircleToCircleOne.symm x)) = f x
    rw [complexCircleToCircleOne.apply_symm_apply]
  have hright : (ContinuousMap.const Circle y).comp circleOneToComplexCircle =
      ContinuousMap.const CircleOne y := by
    rfl
  rw [hleft, hright] at h'
  exact h'

/-- A homotopy after pulling two literal Euclidean-circle maps back to the
complex circle transports along the inverse circle homeomorphism. -/
theorem circleOneMaps_homotopic_of_complexPullbacks
    {Y : Type*} [TopologicalSpace Y]
    {f g : C(CircleOne, Y)}
    (h : (circleOneLoopToComplexCircle f).Homotopic
      (circleOneLoopToComplexCircle g)) :
    f.Homotopic g := by
  have h' := h.comp (ContinuousMap.Homotopic.refl circleOneToComplexCircle)
  have hleft : (circleOneLoopToComplexCircle f).comp circleOneToComplexCircle = f := by
    apply ContinuousMap.ext
    intro x
    change f (complexCircleToCircleOne (complexCircleToCircleOne.symm x)) = f x
    rw [complexCircleToCircleOne.apply_symm_apply]
  have hright : (circleOneLoopToComplexCircle g).comp circleOneToComplexCircle = g := by
    apply ContinuousMap.ext
    intro x
    change g (complexCircleToCircleOne (complexCircleToCircleOne.symm x)) = g x
    rw [complexCircleToCircleOne.apply_symm_apply]
  rw [hleft, hright] at h'
  exact h'

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

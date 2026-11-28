module

public import StableAdams.Topology.Sphere.CubeQuotient.Collapse
public import StableAdams.Topology.Sphere.CubeQuotient.OpenCube
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasepointReflection
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set Topology OnePoint StableAdams.CubeQuotientSphere
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped unitInterval Topology

namespace StableAdams.SphereBottPeriodicity

def euclideanSphere (m : ℕ) : OnePoint (Fin m → ℝ) ≃ₜ Sphere m := by
  let e : OnePoint (Fin m → ℝ) ≃ₜ Sphere m :=
    onePointEquivSphereOfFinrankEq (by simp)
  exact e.trans (rotateToBasepointHomeomorph (e ∞) (spherePoint m))

def cubeSphere (m : ℕ) (hm : 0 < m) : CSph m ≃ₜ Sphere m :=
  (quotientCollapseHomeomorph (Cube.boundary (Fin m)) (bdRel m)
    (fun _ _ ↦ Iff.rfl) (isClosed_cube_boundary m)
    ⟨fun _ ↦ 0, ⟨⟨0, hm⟩, Or.inl rfl⟩⟩).trans
      ((interiorRealHomeomorph m).onePointCongr.trans (euclideanSphere m))

end StableAdams.SphereBottPeriodicity

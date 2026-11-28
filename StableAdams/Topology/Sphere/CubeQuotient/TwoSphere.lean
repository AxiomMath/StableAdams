module

public import StableAdams.Topology.Sphere.CubeQuotient.Collapse
public import StableAdams.Topology.Sphere.CubeQuotient.OpenCube
public import StableAdams.Topology.Sphere.CubeQuotient.BlochProjection
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasepointReflection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set Topology OnePoint StableAdams.ProjectiveLineSphere
open StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
open scoped unitInterval Topology

namespace StableAdams.CubeQuotientSphere

def planeSphereHomeomorph : OnePoint (Fin 2 → ℝ) ≃ₜ StableAdams.ProjectiveLineSphere.Sphere := by
  let e : OnePoint (Fin 2 → ℝ) ≃ₜ StableAdams.ProjectiveLineSphere.Sphere :=
    onePointEquivSphereOfFinrankEq (by simp)
  exact e.trans (rotateToBasepointHomeomorph (e ∞) sphereBasepoint)

theorem planeSphereHomeomorph_infty : planeSphereHomeomorph ∞ = sphereBasepoint := by
  exact rotateToBasepointHomeomorph_fst _ _

variable (r : Setoid (I^(Fin 2)))
  (hr : ∀ a b, r a b ↔ a = b ∨ (a ∈ Cube.boundary (Fin 2) ∧ b ∈ Cube.boundary (Fin 2)))

def quotientSphereHomeomorph : Quotient r ≃ₜ StableAdams.ProjectiveLineSphere.Sphere :=
  (quotientCollapseHomeomorph (Cube.boundary (Fin 2)) r hr
    (isClosed_cube_boundary 2) ⟨fun _ ↦ 0, ⟨0, Or.inl rfl⟩⟩).trans
      ((interiorRealHomeomorph 2).onePointCongr.trans planeSphereHomeomorph)

theorem quotientSphereHomeomorph_boundary (a : I^(Fin 2)) (ha : a ∈ Cube.boundary (Fin 2)) :
    quotientSphereHomeomorph r hr (Quotient.mk r a) = sphereBasepoint := by
  change planeSphereHomeomorph ((interiorRealHomeomorph 2).onePointCongr
    (collapse (Cube.boundary (Fin 2)) a)) = sphereBasepoint
  rw [collapse_mem _ ha]
  exact planeSphereHomeomorph_infty

end StableAdams.CubeQuotientSphere

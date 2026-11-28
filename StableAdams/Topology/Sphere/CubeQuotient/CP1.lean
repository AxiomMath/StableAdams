module

public import StableAdams.Topology.Sphere.CubeQuotient.TwoSphere
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.ProjectiveLineSphere StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
open scoped unitInterval Topology

namespace StableAdams.CubeQuotientSphere

def cubeSphereHomeomorph : CSph 2 ≃ₜ StableAdams.ProjectiveLineSphere.Sphere :=
  quotientSphereHomeomorph (bdRel 2) (fun _ _ ↦ Iff.rfl)

theorem cubeSphereHomeomorph_boundary (a : I^(Fin 2)) (ha : a ∈ Cube.boundary (Fin 2)) :
    cubeSphereHomeomorph (qS 2 a) = sphereBasepoint :=
  quotientSphereHomeomorph_boundary (bdRel 2) (fun _ _ ↦ Iff.rfl) a ha

def cubeGrassHomeomorph : CSph 2 ≃ₜ Grass 1 2 :=
  cubeSphereHomeomorph.trans sphereGrassHomeomorph

theorem cubeGrassHomeomorph_boundary (a : I^(Fin 2)) (ha : a ∈ Cube.boundary (Fin 2)) :
    cubeGrassHomeomorph (qS 2 a) = cp1Pt := by
  change sphereGrassHomeomorph (cubeSphereHomeomorph (qS 2 a)) = cp1Pt
  rw [cubeSphereHomeomorph_boundary a ha, sphereGrassHomeomorph_basepoint]

end StableAdams.CubeQuotientSphere

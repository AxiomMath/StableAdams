module

public import StableAdams.Topology.Sphere.CubeQuotient.FoldingMap
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

open scoped Topology Topology.Homotopy unitInterval

noncomputable section

namespace StableAdams.NorthPoleCubeCollapse

open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.SphereKTheory.DiagonalSupport

/-- The north pole uses the final coordinate. -/
def sphereNorthPole (n : ℕ) : Sphere n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

/-- Swap the first and final coordinates without changing the Euclidean norm. -/
def northCoordinateIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 (Fin.last n))

/-- The coordinate swap restricted to the Euclidean unit sphere. -/
def sphereCoordinateSwap (n : ℕ) : Sphere n ≃ₜ Sphere n :=
  (northCoordinateIsometry n).toHomeomorph.subtype (fun x ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map])

@[simp]
theorem sphereCoordinateSwap_basepoint (n : ℕ) :
    sphereCoordinateSwap n (sphereBasepoint n) = sphereNorthPole n := by
  apply Subtype.ext
  change northCoordinateIsometry n (EuclideanSpace.single 0 1) =
    EuclideanSpace.single (Fin.last n) 1
  simp [northCoordinateIsometry]

/-- The imported cube collapse followed by the explicit coordinate swap. -/
def northCubeToSphere (n : ℕ) : C(I^ Fin n, Sphere n) :=
  (⟨sphereCoordinateSwap n, (sphereCoordinateSwap n).continuous⟩ :
    C(Sphere n, Sphere n)).comp (cubeToSphere n)

@[simp]
theorem northCubeToSphere_boundary (n : ℕ) (x : I^ Fin n)
    (hx : x ∈ Cube.boundary (Fin n)) :
    northCubeToSphere n x = sphereNorthPole n := by
  simp [northCubeToSphere, cubeToSphere_boundary n x hx]

theorem northCubeToSphere_surjective (n : ℕ) :
    Function.Surjective (northCubeToSphere (n + 1)) :=
  (sphereCoordinateSwap (n + 1)).surjective.comp (cubeToSphere_surjective n)

theorem isQuotientMap_northCubeToSphere (n : ℕ) :
    Topology.IsQuotientMap (northCubeToSphere (n + 1)) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (northCubeToSphere_surjective n) (northCubeToSphere (n + 1)).continuous

theorem northCubeToSphere_eq_iff (n : ℕ) (x y : I^ Fin n) :
    northCubeToSphere n x = northCubeToSphere n y ↔
      x = y ∨ (x ∈ Cube.boundary (Fin n) ∧ y ∈ Cube.boundary (Fin n)) := by
  change sphereCoordinateSwap n (cubeToSphere n x) =
    sphereCoordinateSwap n (cubeToSphere n y) ↔ _
  rw [(sphereCoordinateSwap n).injective.eq_iff, cubeToSphere_eq_iff]

theorem northCubeToSphere_eq_northPole_iff (n : ℕ) (x : I^ Fin (n + 1)) :
    northCubeToSphere (n + 1) x = sphereNorthPole (n + 1) ↔
      x ∈ Cube.boundary (Fin (n + 1)) := by
  let z : I^ Fin (n + 1) := fun _ ↦ 0
  have hz : z ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  rw [← northCubeToSphere_boundary (n + 1) z hz, northCubeToSphere_eq_iff]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact hz
    · exact hx
  · intro hx
    exact Or.inr ⟨hx, hz⟩

end StableAdams.NorthPoleCubeCollapse

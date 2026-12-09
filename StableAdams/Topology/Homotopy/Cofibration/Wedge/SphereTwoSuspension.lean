module

public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SuspensionDeformation
public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Sphere.Suspension
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Pointed suspension model of the exact Bott two-sphere

The canonical Euclidean suspension homeomorphism has an upper pole on S².
A reflection of the ambient Euclidean space carries that pole to the actual
`bottNorth` used by the projection-cycle Bott class. Thus the homotopy on
products of suspensions transports without a basepoint mismatch.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

abbrev CircleOne := Sphere 1

instance : Nonempty CircleOne := ⟨spherePoint 1⟩

private def suspensionSphereTwo : Suspension CircleOne ≃ₜ SphereTwo :=
  Suspension.euclideanSphereHomeomorph 2 (by omega)

/-- The canonical suspension upper pole before its orthogonal adjustment. -/
def unadjustedNorth : SphereTwo :=
  suspensionSphereTwo (upperPole CircleOne)

/-- A reflection carrying the canonical upper pole to the actual Bott north
pole. -/
def northReflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ ((unadjustedNorth : EuclideanSpace ℝ (Fin 3)) -
    (bottNorth : EuclideanSpace ℝ (Fin 3))))ᗮ.reflection

theorem northReflection_unadjustedNorth :
    northReflection unadjustedNorth.1 = bottNorth.1 := by
  have hnorm : ‖(unadjustedNorth : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(bottNorth : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [mem_sphere_zero_iff_norm.mp unadjustedNorth.property,
      mem_sphere_zero_iff_norm.mp bottNorth.property]
  exact Submodule.reflection_sub hnorm

/-- The suspension model whose upper pole is exactly `bottNorth`. -/
def pointedSphereTwoHomeomorph : Suspension CircleOne ≃ₜ SphereTwo :=
  suspensionSphereTwo.trans northReflection.unitSphereHomeomorph

theorem pointedSphereTwoHomeomorph_upperPole :
    pointedSphereTwoHomeomorph (upperPole CircleOne) = bottNorth := by
  apply Subtype.ext
  exact northReflection_unadjustedNorth

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR

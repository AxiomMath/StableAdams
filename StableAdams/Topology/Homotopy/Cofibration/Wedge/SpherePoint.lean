module

public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SuspensionPole
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereSuspension
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Controlled deformation at any point of a literal Euclidean sphere

The suspension upper pole admits a checked controlled deformation. A
reflection of the ambient Euclidean space sends the image of that upper pole
to any chosen point of the literal unit sphere, so the deformation transports
through a pointed homeomorphism.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR

private instance sphereNonempty (q : ℕ) : Nonempty (Sphere q) :=
  ⟨spherePoint q⟩

/-- The canonical image of the suspension upper pole on the next sphere. -/
def sphereUnadjustedUpperPole (q : ℕ) : Sphere (q + 1) :=
  sphereSuspensionHomeomorph q (upperPole (Sphere q))

/-- Reflect the canonical upper pole to a prescribed sphere point. -/
def spherePoleReflection (q : ℕ) (a : Sphere (q + 1)) :
    EuclideanSpace ℝ (Fin ((q + 1) + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin ((q + 1) + 1)) :=
  (ℝ ∙ ((sphereUnadjustedUpperPole q :
      EuclideanSpace ℝ (Fin ((q + 1) + 1))) - a.1))ᗮ.reflection

theorem spherePoleReflection_upperPole (q : ℕ) (a : Sphere (q + 1)) :
    spherePoleReflection q a (sphereUnadjustedUpperPole q).1 = a.1 := by
  have hnorm : ‖(sphereUnadjustedUpperPole q :
        EuclideanSpace ℝ (Fin ((q + 1) + 1)))‖ = ‖a.1‖ := by
    rw [mem_sphere_zero_iff_norm.mp (sphereUnadjustedUpperPole q).property,
      mem_sphere_zero_iff_norm.mp a.property]
  exact Submodule.reflection_sub hnorm

/-- The suspension model of the literal sphere with its upper pole at `a`. -/
def spherePointedSuspensionHomeomorph (q : ℕ) (a : Sphere (q + 1)) :
    Suspension (Sphere q) ≃ₜ Sphere (q + 1) :=
  (sphereSuspensionHomeomorph q).trans
    (spherePoleReflection q a).unitSphereHomeomorph

theorem spherePointedSuspensionHomeomorph_upperPole
    (q : ℕ) (a : Sphere (q + 1)) :
    spherePointedSuspensionHomeomorph q a (upperPole (Sphere q)) = a := by
  apply Subtype.ext
  exact spherePoleReflection_upperPole q a

/-- Every point of a positive-dimensional literal unit sphere has an explicit
controlled deformation. -/
def sphereControlledPoint (q : ℕ) (a : Sphere (q + 1)) :
    ControlledPointDeformation (Sphere (q + 1)) a := by
  simpa only [spherePointedSuspensionHomeomorph_upperPole] using
    (upperPoleControlledPoint (X := Sphere q)).mapHomeomorph
      (spherePointedSuspensionHomeomorph q a)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

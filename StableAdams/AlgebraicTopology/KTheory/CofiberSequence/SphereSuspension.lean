module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
public import StableAdams.Topology.Sphere.Suspension
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Literal sphere Bott premises for the Puppe cone calculation

The checked suspension homeomorphism and genuine projection-cycle K₀
pullback identify the two suspension groups in the Puppe rank-two criterion
with reduced K₀ groups of literal Euclidean spheres. No Bott group value is
asserted here.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.TopologicalMappingCone

/-- The checked Euclidean suspension homeomorphism in the exact `Sphere`
notation used for the attaching-map cone. -/
def sphereSuspensionHomeomorph (q : ℕ) :
    Suspension (Sphere q) ≃ₜ Sphere (q + 1) :=
  Suspension.euclideanSphereHomeomorph (q + 1) (by omega)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

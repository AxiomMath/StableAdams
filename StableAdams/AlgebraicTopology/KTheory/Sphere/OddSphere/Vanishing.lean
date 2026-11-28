module

public import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.VanishingOfBottSurjective
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.RightInverse
import StableAdams.Topology.Sphere.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional literal odd-sphere finite-projection K₀ vanishing

The genuine reverse parametric Bott identity supplies all odd-sphere
forward surjectivity instances. The explicit sphere/Bott cofiber step then
propagates the source-bound S¹ zero group through every odd dimension.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

/-- The actual finite-projection forward Bott map is surjective on every
literal positive odd sphere. -/
theorem positiveOddSphereBottSurjectivity : PositiveOddSphereBottSurjectivity := by
  intro m q
  exact ⟨bottSplittingInverseCandidate q,
    bottSplittingForward_inverseCandidate q⟩

/-- The required unconditional vanishing theorem for all literal odd
Euclidean spheres at the canonical point. -/
theorem reducedKZero_oddSphere_zero (m : ℕ) :
    ∀ a : ReducedKZeroSpace (Sphere (2 * m + 1))
      (spherePoint (2 * m + 1)), a = 0 :=
  reducedKZero_oddSphere_zero_of_forward_surjective
    positiveOddSphereBottSurjectivity m

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.Reconstruction
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.GenerationOfProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduced S² K₀ generation from finite loop projectors

The checked hemisphere recovery represents every finite projection's pointed
class by an explicit finite loop projector. Combining that representation
with group completion leaves one precise loop-projector cyclicity input.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory HemisphereStable

/-- If every explicit finite unitary-loop projector has reduced class in
the integral span of Bott, then Bott generates the whole pointed reduced
projection-cycle K₀ of the literal Euclidean two-sphere. -/
theorem bottReduced_cyclic_of_loopSphereProjectors
    (z₀ : Equator)
    (h : ∀ (N : ℕ) (U : C(CircleOne, UnitaryMatrices N)),
      ∃ k : ℤ,
        KZeroSpace.reducedPart bottNorth
          (loopSphereProjection (unitaryAdjointLoop U)).toKZero =
          k • bottReducedKZero bottNorth)
    (a : ReducedKZeroSpace SphereTwo bottNorth) :
    ∃ k : ℤ, a = k • bottReducedKZero bottNorth := by
  apply bottReduced_cyclic_of_finite_projection
  intro n p
  obtain ⟨N, U, hp⟩ :=
    exists_loopSphereProjection_reducedPart_eq p z₀ bottNorth
  obtain ⟨k, hk⟩ := h N U
  exact ⟨k, hp.trans hk⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

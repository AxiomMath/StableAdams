module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
import all TauCeti.Geometry.Sphere.Circle
public import Mathlib.Analysis.Complex.Circle
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.Circle.StableTriviality
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.BasepointIndependence
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Homeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vanishing of reduced projection-cycle K₀ on the literal Euclidean S¹

Every reduced virtual class has one finite projection representative. The
checked stable circle trivialization makes that representative's reduced
part zero, and the circle homeomorphism transports the result to the exact
sphere used by the benchmark.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Every pointed reduced projection-cycle K₀ class at the circle identity
vanishes. -/
theorem circle_reducedKZero_eq_zero_at_one
    (a : ReducedKZeroSpace Circle 1) : a = 0 := by
  obtain ⟨n, p, hp⟩ := reducedPart_projection_surjective (1 : Circle) a
  have hz : KZeroSpace.reducedPart (1 : Circle) p.toKZero = 0 := by
    apply Subtype.ext
    change p.toKZero - KZeroSpace.constant Circle
      (KZeroSpace.pointEval (1 : Circle) p.toKZero) = 0
    exact sub_eq_zero.mpr (circleProjection_toKZero_eq_constant p)
  exact hp.symm.trans hz

/-- Reduced projection-cycle K₀ vanishes at every point of the complex
circle. -/
theorem circle_reducedKZero_eq_zero (x : Circle)
    (a : ReducedKZeroSpace Circle x) : a = 0 := by
  let e := ReducedKZeroSpace.basepointEquiv x (1 : Circle)
  apply e.injective
  simpa only [map_zero] using circle_reducedKZero_eq_zero_at_one (e a)

/-- Every pointed reduced projection-cycle K₀ class on the literal Euclidean
one-sphere is zero. -/
theorem literalSphereOne_reducedKZero_eq_zero
    (a : ReducedKZeroSpace (Sphere 1) (spherePoint 1)) : a = 0 :=
  ReducedKZeroSpace.zero_of_homeomorph_zero
    TauCeti.EuclideanSpace.sphereHomeomorphCircle (spherePoint 1)
    (circle_reducedKZero_eq_zero _)
    a

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

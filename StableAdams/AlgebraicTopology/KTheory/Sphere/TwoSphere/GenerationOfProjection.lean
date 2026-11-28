module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.ProjectionFamilyGeneration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Literal Bott S² importer of the finite-family generation reducer

The remaining input is an integer-multiple calculation for each finite
projection family. This theorem states the exact group-completion step on the
benchmark's pointed Euclidean two-sphere.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

/-- If every finite projection's reduced S² class is a multiple of the
literal Bott class, then every pointed reduced K₀ class is such a multiple. -/
theorem bottReduced_cyclic_of_finite_projection
    (h : ∀ (n : ℕ) (p : ProjectionFamily SphereTwo (Fin n)),
      ∃ k : ℤ,
        KZeroSpace.reducedPart bottNorth p.toKZero =
          k • bottReducedKZero bottNorth)
    (a : ReducedKZeroSpace SphereTwo bottNorth) :
    ∃ k : ℤ, a = k • bottReducedKZero bottNorth :=
  reducedKZero_eq_zsmul_of_projectionFamilies
    bottNorth (bottReducedKZero bottNorth) h a

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.DescentOfIsoInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.IsoInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional descent of the parametric hemisphere transition index

Stable swap conjugacy proves the arbitrary rectangular isomorphism premise
for the finite transition index. The checked conditional descent now defines
an additive map on the actual projection-cycle K₀ group.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]

/-- The canonical finite transition index is invariant under every
rectangular finite projection isomorphism. -/
theorem canonicalIndexIsoInvariant (z : Equator) :
    CanonicalIndexIsoInvariant (X := X) z := by
  intro m n P Q e
  exact (canonicalParametricTransitionIndex_iso e z).symm

/-- The additive transition-index map on actual projection-cycle K₀. -/
def canonicalParametricTransitionIndexHom (z : Equator) :
    KZeroSpace (X × SphereTwo) →+ KZeroSpace X :=
  canonicalKZeroHomOfIsoInvariant z (canonicalIndexIsoInvariant z)

/-- The descended map retains the computed finite-family value on every
positive projection class. -/
theorem canonicalParametricTransitionIndexHom_projection
    (z : Equator) {n : ℕ}
    (P : ProjectionFamily (X × SphereTwo) (Fin n)) :
    canonicalParametricTransitionIndexHom z P.toKZero =
      canonicalParametricTransitionIndex P z :=
  canonicalKZeroHomOfIsoInvariant_projection z
    (canonicalIndexIsoInvariant z) P

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

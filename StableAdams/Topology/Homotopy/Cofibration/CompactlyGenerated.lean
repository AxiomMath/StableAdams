module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The homotopy extension property and a point obstruction

`HasHEP A` is the ordinary homotopy extension property of `A ⊆ X` tested against all spaces
of the same universe; `HasHEPk A` is the version tested in compactly generated spaces with
k-ified cylinders `A ×_k I`, `X ×_k I`. If every continuous path in `X` is constant and `{e}`
has either property, then `e` is an open point.
-/

open TopologicalSpace unitInterval

namespace StableAdams.SectionedFibrationClassification

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The homotopy extension property tested in compactly generated spaces, with k-ified
cylinders. -/
def HasHEPk (A : Set X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] (f : X → Y) (H : A × I → Y),
    Continuous f → @Continuous (A × I) Y (compactlyGenerated.{u} (A × I)) _ H →
    (∀ a : A, H (a, 0) = f a) →
      ∃ F : X × I → Y, @Continuous (X × I) Y (compactlyGenerated.{u} (X × I)) _ F ∧
        (∀ x, F (x, 0) = f x) ∧ ∀ (a : A) t, F (a, t) = H (a, t)

/-- A type synonym carrying the k-ification of a topology. -/
def KSpace (Y : Type u) : Type u := Y

instance (Y : Type u) [TopologicalSpace Y] : TopologicalSpace (KSpace Y) :=
  compactlyGenerated.{u} Y

instance (Y : Type u) [TopologicalSpace Y] : UCompactlyGeneratedSpace.{u} (KSpace Y) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Y

end StableAdams.SectionedFibrationClassification

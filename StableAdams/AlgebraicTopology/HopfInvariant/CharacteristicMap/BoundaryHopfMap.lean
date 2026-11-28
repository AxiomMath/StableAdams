module

public import StableAdams.Topology.Sphere.JoinProductDiskBoundary
public import StableAdams.Topology.Homotopy.Join.Suspension

@[expose] public section

/-!
# The actual Hopf construction on the product-disk boundary

This file uses the literal pair of Euclidean closed disks and the
join-to-boundary homeomorphism.  It identifies the corner of the two boundary
faces with join time one half and evaluates the quotient Hopf map there.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap

open StableAdams.SphereKTheory.JoinProductDiskBoundary

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) : Set (E d) := Metric.sphere (0 : E d) 1
abbrev D (d : ℕ) : Set (E d) := Metric.closedBall (0 : E d) 1

/-- Literal boundary of the product of two Euclidean closed unit disks. -/
def boundary (d : ℕ) : Set (E d × E d) :=
  (S d ×ˢ D d) ∪ (D d ×ˢ S d)

/-- The join homeomorphism in the literal product-disk model. -/
def joinBoundary (d : ℕ) (hd : 0 < d) :
    TopologicalJoin (S d) (S d) ≃ₜ boundary d :=
  euclideanJoinProductDiskBoundary d hd

/-- The shared corner of the two product-disk boundary faces. -/
def corner (d : ℕ) (x y : S d) : boundary d :=
  ⟨((x : E d), (y : E d)), Or.inl
    ⟨x.property, Metric.sphere_subset_closedBall y.property⟩⟩

/-- Join time one half is exactly the shared corner of the two faces. -/
theorem joinBoundary_mk_half (d : ℕ) (hd : 0 < d) (x y : S d) :
    joinBoundary d hd (TopologicalJoin.mk x halfTime y) = corner d x y := by
  haveI : Nonempty (S d) := TopologicalJoin.euclidean_unitSphere_nonempty d hd
  apply Subtype.ext
  exact joinProductDiskBoundary_mk_half x y

/-- The actual quotient Hopf map, viewed on the product-disk boundary. -/
def boundaryHopfMap (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) : C(boundary d, Suspension (S d)) :=
  ⟨fun z => TopologicalJoin.toSuspension μ ((joinBoundary d hd).symm z),
    (TopologicalJoin.toSuspension μ).continuous.comp (joinBoundary d hd).symm.continuous⟩

/-- At the corner, the product-disk attaching map is the suspension of the
original multiplication evaluated on the two sphere coordinates. -/
theorem boundaryHopfMap_corner (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) (x y : S d) :
    boundaryHopfMap d hd μ (corner d x y) =
      Suspension.mk halfTime (μ (x, y)) := by
  rw [← joinBoundary_mk_half d hd x y]
  simp [boundaryHopfMap]

end StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap

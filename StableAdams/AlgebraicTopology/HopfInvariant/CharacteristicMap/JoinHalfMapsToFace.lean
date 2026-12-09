module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProductDisk
import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfFaceCoordinates

@[expose] public section

/-!
# Literal Euclidean disk faces under the join boundary homeomorphism
-/

noncomputable section

namespace StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces

open StableAdams.SphereKTheory.ProductDiskCharacteristic

/-- In the lower half of the join parameter, the first coordinate of the
literal product-disk boundary is the original first sphere point. -/
theorem joinBoundary_mk_left_fst (d : ℕ) (hd : 0 < d)
    (x y : S d) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    ((StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y) : B d) : E d × E d).1 = (x : E d) := by
  haveI : Nonempty (S d) := TopologicalJoin.euclidean_unitSphere_nonempty d hd
  exact StableAdams.SphereKTheory.HopfProductDiskFaceGeometry.joinProductDiskBoundary_mk_left_fst x y t ht

/-- In the upper half of the join parameter, the second coordinate of the
literal product-disk boundary is the original second sphere point. -/
theorem joinBoundary_mk_right_snd (d : ℕ) (hd : 0 < d)
    (x y : S d) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    ((StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y) : B d) : E d × E d).2 = (y : E d) := by
  haveI : Nonempty (S d) := TopologicalJoin.euclidean_unitSphere_nonempty d hd
  exact StableAdams.SphereKTheory.HopfProductDiskFaceGeometry.joinProductDiskBoundary_mk_right_snd x y t ht

/-- The lower half of the join lies in the literal `S_d × D_d` face of
the product-disk boundary. -/
theorem joinBoundary_mk_mem_leftFace (d : ℕ) (hd : 0 < d)
    (x y : S d) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y) : E d × E d) ∈ S d ×ˢ D d := by
  let z : B d := StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
    (TopologicalJoin.mk x t y)
  change (z : E d × E d).1 ∈ S d ∧ (z : E d × E d).2 ∈ D d
  constructor
  · rw [show (z : E d × E d).1 = (x : E d) from
      joinBoundary_mk_left_fst d hd x y t ht]
    exact x.property
  · rcases z.property with hz | hz
    · exact hz.2
    · exact Metric.sphere_subset_closedBall hz.2

/-- The upper half of the join lies in the literal `D_d × S_d` face of
the product-disk boundary. -/
theorem joinBoundary_mk_mem_rightFace (d : ℕ) (hd : 0 < d)
    (x y : S d) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y) : E d × E d) ∈ D d ×ˢ S d := by
  let z : B d := StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
    (TopologicalJoin.mk x t y)
  change (z : E d × E d).1 ∈ D d ∧ (z : E d × E d).2 ∈ S d
  constructor
  · rcases z.property with hz | hz
    · exact Metric.sphere_subset_closedBall hz.1
    · exact hz.1
  · rw [show (z : E d × E d).2 = (y : E d) from
      joinBoundary_mk_right_snd d hd x y t ht]
    exact y.property

end StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces

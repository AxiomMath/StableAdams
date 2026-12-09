module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProductDisk
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfIffFace

@[expose] public section

/-!
# Join half-spaces as the two literal product-disk faces

The join quotient retains its interval time coordinate. The checked exact
face membership formulas therefore restrict the global join-boundary
homeomorphism to homeomorphisms from its two closed time halves to the
literal product-disk faces. This supplies inverse face maps without any
choice of a normalized sphere direction at the disk center.
-/

noncomputable section

namespace StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph

open StableAdams.SphereKTheory.ProductDiskCharacteristic

/-- The continuous time coordinate of an arbitrary topological join. -/
def joinTime {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalJoin X Y → unitInterval :=
  TopologicalJoin.lift (fun a : (X × unitInterval) × Y => a.1.2)
    (by intro a b h; exact h.1)

@[simp] theorem joinTime_mk {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (t : unitInterval) (y : Y) :
    joinTime (TopologicalJoin.mk x t y) = t := rfl

/-- The closed lower time half of the join of the two literal spheres. -/
def lowerJoinHalf (d : ℕ) : Set (TopologicalJoin (S d) (S d)) :=
  {z | ((joinTime z : unitInterval) : ℝ) ≤ 1 / 2}

/-- The closed upper time half of the join of the two literal spheres. -/
def upperJoinHalf (d : ℕ) : Set (TopologicalJoin (S d) (S d)) :=
  {z | 1 / 2 ≤ ((joinTime z : unitInterval) : ℝ)}

/-- The first literal face, as a subset of the product-disk boundary. -/
def leftFace (d : ℕ) : Set (B d) :=
  {b | (b : E d × E d) ∈ S d ×ˢ D d}

/-- The second literal face, as a subset of the product-disk boundary. -/
def rightFace (d : ℕ) : Set (B d) :=
  {b | (b : E d × E d) ∈ D d ×ˢ S d}

/-- The characteristic boundary homeomorphism maps the lower closed join
half onto precisely the first literal product-disk face. -/
theorem lowerJoinHalf_iff_leftFace (d : ℕ) (hd : 0 < d)
    (z : TopologicalJoin (S d) (S d)) :
    z ∈ lowerJoinHalf d ↔
      StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd z ∈ leftFace d := by
  rcases TopologicalJoin.exists_rep z with ⟨x, t, y, rfl⟩
  simpa only [lowerJoinHalf, leftFace, Set.mem_ofPred_eq, joinTime_mk] using
    (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_leftFace_iff
      d hd x y t).symm

/-- The characteristic boundary homeomorphism maps the upper closed join
half onto precisely the second literal product-disk face. -/
theorem upperJoinHalf_iff_rightFace (d : ℕ) (hd : 0 < d)
    (z : TopologicalJoin (S d) (S d)) :
    z ∈ upperJoinHalf d ↔
      StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd z ∈ rightFace d := by
  rcases TopologicalJoin.exists_rep z with ⟨x, t, y, rfl⟩
  simpa only [upperJoinHalf, rightFace, Set.mem_ofPred_eq, joinTime_mk] using
    (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_rightFace_iff
      d hd x y t).symm

end StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph

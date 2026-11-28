module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProductDisk
import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfMapsToFace

@[expose] public section

set_option backward.privateInPublic true

/-!
# Exact identification of join halves with the two product-disk faces

The forward containment follows from the radial coordinate formula. For the
reverse direction, a point in both product-disk faces is a corner point.
Injectivity of the join boundary homeomorphism then forces its join time to
be exactly one half. Thus the two literal boundary faces are precisely the
images of the two closed join hemispheres.
-/

noncomputable section

namespace StableAdams.SphereKTheory.HopfProductDiskFaceReverse

open StableAdams.SphereKTheory.ProductDiskCharacteristic

private theorem join_mk_time_eq (d : ℕ) (x x' y y' : S d)
    (t t' : unitInterval)
    (h : TopologicalJoin.mk x t y = TopologicalJoin.mk x' t' y') :
    t = t' := by
  have hs : TopologicalJoin.sphereRepresentative ((x, t), y) =
      TopologicalJoin.sphereRepresentative ((x', t'), y') := by
    have hh := congrArg (TopologicalJoin.sphereMap (E := E d) (F := E d)) h
    simpa only [TopologicalJoin.sphereMap_mk] using hh
  exact (TopologicalJoin.sphereRepresentative_eq_imp_rel
    ((x, t), y) ((x', t'), y') hs).1

/-- A join point maps into the first literal product-disk face exactly when
its join time is at most one half. -/
theorem joinBoundary_mk_mem_leftFace_iff (d : ℕ) (hd : 0 < d)
    (x y : S d) (t : unitInterval) :
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y) : E d × E d) ∈ S d ×ˢ D d ↔
      (t : ℝ) ≤ 1 / 2 := by
  constructor
  · intro hmem
    by_contra hnot
    have ht : (1 / 2 : ℝ) < (t : ℝ) := lt_of_not_ge hnot
    let z : B d := StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y)
    have hmem' : (z : E d × E d) ∈ S d ×ˢ D d := hmem
    let x' : S d := ⟨(z : E d × E d).1, hmem'.1⟩
    have hy : (z : E d × E d).2 = (y : E d) :=
      StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_right_snd
        d hd x y t (le_of_lt ht)
    have hz : z = StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.corner d x' y := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact hy
    have hq : TopologicalJoin.mk x t y =
        TopologicalJoin.mk x' StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime y := by
      apply (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd).injective
      rw [StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary_mk_half]
      exact hz
    have htime : t = StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime :=
      join_mk_time_eq d x x' y y t StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime hq
    have htime' := congrArg (fun u : unitInterval => (u : ℝ)) htime
    change (t : ℝ) = (1 / 2 : ℝ) at htime'
    exact (ne_of_gt ht) htime'
  · intro ht
    exact StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_mem_leftFace
      d hd x y t ht

/-- A join point maps into the second literal product-disk face exactly when
its join time is at least one half. -/
theorem joinBoundary_mk_mem_rightFace_iff (d : ℕ) (hd : 0 < d)
    (x y : S d) (t : unitInterval) :
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y) : E d × E d) ∈ D d ×ˢ S d ↔
      1 / 2 ≤ (t : ℝ) := by
  constructor
  · intro hmem
    by_contra hnot
    have ht : (t : ℝ) < (1 / 2 : ℝ) := lt_of_not_ge hnot
    let z : B d := StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd
      (TopologicalJoin.mk x t y)
    have hmem' : (z : E d × E d) ∈ D d ×ˢ S d := hmem
    let y' : S d := ⟨(z : E d × E d).2, hmem'.2⟩
    have hx : (z : E d × E d).1 = (x : E d) :=
      StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_left_fst
        d hd x y t (le_of_lt ht)
    have hz : z = StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.corner d x y' := by
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · rfl
    have hq : TopologicalJoin.mk x t y =
        TopologicalJoin.mk x StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime y' := by
      apply (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d hd).injective
      rw [StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary_mk_half]
      exact hz
    have htime : t = StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime :=
      join_mk_time_eq d x x y y' t StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime hq
    have htime' := congrArg (fun u : unitInterval => (u : ℝ)) htime
    change (t : ℝ) = (1 / 2 : ℝ) at htime'
    exact (ne_of_lt ht) htime'
  · intro ht
    exact StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_mem_rightFace
      d hd x y t ht

end StableAdams.SphereKTheory.HopfProductDiskFaceReverse

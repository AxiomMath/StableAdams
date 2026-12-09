module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.FixedUnitSliceTarget
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfMapsToFace
import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfIffFace
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Entire fixed-coordinate slices in the join quotient

A product-disk slice at a fixed boundary point lies on a literal boundary
face. Its inverse join representative can be chosen with that same sphere
coordinate fixed. Thus the entire target-sphere characteristic slice, and
not only its boundary, is a suspension of a multiplication restriction.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfProductDiskUnitSliceJoin

open StableAdams.SphereKTheory.ProductDiskCharacteristic
open StableAdams.SphereKTheory.HopfProductDiskUnitSlices
open StableAdams.SphereKTheory.HopfProductDiskUnitSliceTarget

private abbrev f (d : ℕ) (hd : 1 < d) (μ : C(S d × S d, S d)) :=
  StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactJoinHopfMap d hd μ

/-- A right-fixed disk point, viewed in the literal product-disk boundary. -/
def rightBoundaryPoint (d : ℕ) (e : S d) (x : D d) : B d :=
  ⟨((x : E d), (e : E d)), Or.inr ⟨x.property, e.property⟩⟩

/-- A left-fixed disk point, viewed in the literal product-disk boundary. -/
def leftBoundaryPoint (d : ℕ) (e : S d) (x : D d) : B d :=
  ⟨((e : E d), (x : E d)), Or.inl ⟨e.property, x.property⟩⟩

theorem continuous_rightBoundaryPoint (d : ℕ) (e : S d) :
    Continuous (rightBoundaryPoint d e) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk continuous_const

theorem continuous_leftBoundaryPoint (d : ℕ) (e : S d) :
    Continuous (leftBoundaryPoint d e) := by
  apply Continuous.subtype_mk
  exact continuous_const.prodMk continuous_subtype_val

theorem rightFixedSlice_eq_boundaryEmbedding (d : ℕ) (e : S d) (x : D d) :
    rightFixedSlice d e x = boundaryEmbedding d (rightBoundaryPoint d e x) := by
  apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem leftFixedSlice_eq_boundaryEmbedding (d : ℕ) (e : S d) (x : D d) :
    leftFixedSlice d e x = boundaryEmbedding d (leftBoundaryPoint d e x) := by
  apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- Inverse join coordinate of a right-fixed disk slice. -/
def rightJoinSlice (d : ℕ) (hd : 1 < d) (e : S d) :
    C(D d, TopologicalJoin (S d) (S d)) :=
  ⟨fun x => (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)).symm
    (rightBoundaryPoint d e x),
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)).symm.continuous.comp
      (continuous_rightBoundaryPoint d e)⟩

/-- Inverse join coordinate of a left-fixed disk slice. -/
def leftJoinSlice (d : ℕ) (hd : 1 < d) (e : S d) :
    C(D d, TopologicalJoin (S d) (S d)) :=
  ⟨fun x => (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)).symm
    (leftBoundaryPoint d e x),
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)).symm.continuous.comp
      (continuous_leftBoundaryPoint d e)⟩

/-- A right-fixed disk slice has a join representative with right sphere
coordinate exactly equal to the fixed point. -/
theorem rightJoinSlice_exists_fixed_rep (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    ∃ u : S d, ∃ t : unitInterval,
      rightJoinSlice d hd e x = TopologicalJoin.mk u t e := by
  obtain ⟨u, t, v, hz⟩ := TopologicalJoin.exists_rep (rightJoinSlice d hd e x)
  have hb : StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)
      (TopologicalJoin.mk u t v) = rightBoundaryPoint d e x := by
    rw [← hz]
    exact Homeomorph.apply_symm_apply _ _
  have ht : 1 / 2 ≤ (t : ℝ) :=
    (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_rightFace_iff
      d (by omega) u v t).mp (by
        rw [hb]
        exact ⟨x.property, e.property⟩)
  have hv : v = e := by
    have hh := StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_right_snd
      d (by omega) u v t ht
    rw [hb] at hh
    exact Subtype.ext hh.symm
  subst v
  exact ⟨u, t, hz⟩

/-- A left-fixed disk slice has a join representative with left sphere
coordinate exactly equal to the fixed point. -/
theorem leftJoinSlice_exists_fixed_rep (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    ∃ t : unitInterval, ∃ v : S d,
      leftJoinSlice d hd e x = TopologicalJoin.mk e t v := by
  obtain ⟨u, t, v, hz⟩ := TopologicalJoin.exists_rep (leftJoinSlice d hd e x)
  have hb : StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)
      (TopologicalJoin.mk u t v) = leftBoundaryPoint d e x := by
    rw [← hz]
    exact Homeomorph.apply_symm_apply _ _
  have ht : (t : ℝ) ≤ 1 / 2 :=
    (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_leftFace_iff
      d (by omega) u v t).mp (by
        rw [hb]
        exact ⟨e.property, x.property⟩)
  have hu : u = e := by
    have hh := StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_left_fst
      d (by omega) u v t ht
    rw [hb] at hh
    exact Subtype.ext hh.symm
  subst u
  exact ⟨t, v, hz⟩

/-- The entire right-fixed target disk is the Hopf suspension map on its
inverse join slice, in exact target-sphere coordinates. -/
theorem rightFixedSliceTarget_eq_toSuspension (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) (x : D d) :
    rightFixedSliceTarget d hd μ e x =
      StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
        (TopologicalJoin.toSuspension μ (rightJoinSlice d hd e x)) := by
  apply StableAdams.SphereKTheory.TopologicalMappingCone.Relative.base_injective (f d hd μ)
  rw [base_rightFixedSliceTarget, rightFixedSlice_eq_boundaryEmbedding,
    StableAdams.SphereKTheory.HopfExactHemispherePairs.exactCharacteristicAmbient_boundary]
  rfl

/-- The entire left-fixed target disk is the Hopf suspension map on its
inverse join slice, in exact target-sphere coordinates. -/
theorem leftFixedSliceTarget_eq_toSuspension (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) (x : D d) :
    leftFixedSliceTarget d hd μ e x =
      StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
        (TopologicalJoin.toSuspension μ (leftJoinSlice d hd e x)) := by
  apply StableAdams.SphereKTheory.TopologicalMappingCone.Relative.base_injective (f d hd μ)
  rw [base_leftFixedSliceTarget, leftFixedSlice_eq_boundaryEmbedding,
    StableAdams.SphereKTheory.HopfExactHemispherePairs.exactCharacteristicAmbient_boundary]
  rfl

/-- First-coordinate projection as a continuous multiplication. -/
def firstProjection (d : ℕ) : C(S d × S d, S d) :=
  ⟨Prod.fst, continuous_fst⟩

/-- Second-coordinate projection as a continuous multiplication. -/
def secondProjection (d : ℕ) : C(S d × S d, S d) :=
  ⟨Prod.snd, continuous_snd⟩

end StableAdams.SphereKTheory.HopfProductDiskUnitSliceJoin

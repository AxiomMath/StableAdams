module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.FixedUnitSliceJoin
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.HemisphereBands

import all TauCeti.Topology.Category.TopPair
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfMapsToFace
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.JoinHalfIffFace
public import StableAdams.Topology.Homotopy.MappingCone.BaseEmbedding

@[expose] public section

set_option backward.privateInPublic true

/-!
# Projection reference slices cover the closed target hemispheres

The first-projection reference slice on a fixed-right product-disk face
is a homeomorphism onto the upper closed suspension hemisphere. The
second-projection reference slice on a fixed-left face is the symmetric
homeomorphism onto the lower closed hemisphere. Their sphere boundaries
are exactly the equator.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere

open StableAdams.SphereKTheory.ProductDiskCharacteristic
open StableAdams.SphereKTheory.ProductDiskCharacteristicPair
open StableAdams.SphereKTheory.HopfProductDiskUnitSliceJoin
open StableAdams.SphereKTheory.HopfProductDiskUnitSliceTarget
open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.HopfExactHemisphereBands
open StableAdams.SphereKTheory.DiskRelativeTop

private abbrev target (d : ℕ) := StableAdams.SphereKTheory.SphereCohomology.Sphere d
private abbrev targetHomeo (d : ℕ) (hd : 1 < d) :=
  StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
private abbrev joinBoundary (d : ℕ) (hd : 1 < d) :=
  StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega : 0 < d)

/-- The exact target equator, defined by suspension time one half. -/
def targetEquator (d : ℕ) (hd : 1 < d) : Set (target d) :=
  {y | StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((targetHomeo d hd).symm y) = StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime}

private theorem joinBoundary_rightJoinSlice (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    joinBoundary d hd (rightJoinSlice d hd e x) = rightBoundaryPoint d e x :=
  (joinBoundary d hd).apply_symm_apply _

private theorem joinBoundary_leftJoinSlice (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    joinBoundary d hd (leftJoinSlice d hd e x) = leftBoundaryPoint d e x :=
  (joinBoundary d hd).apply_symm_apply _

/-- The inverse join point of a right-fixed disk slice has time in the
upper closed join half. -/
theorem rightJoinSlice_time_ge_half (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) (u : S d) (t : unitInterval)
    (h : rightJoinSlice d hd e x = TopologicalJoin.mk u t e) :
    (1 / 2 : ℝ) ≤ t := by
  have hb : joinBoundary d hd (TopologicalJoin.mk u t e) =
      rightBoundaryPoint d e x := by
    rw [← h]
    exact joinBoundary_rightJoinSlice d hd e x
  exact (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_rightFace_iff
    d (by omega) u e t).mp (by
      rw [hb]
      exact ⟨x.property, e.property⟩)

/-- The inverse join point of a left-fixed disk slice has time in the
lower closed join half. -/
theorem leftJoinSlice_time_le_half (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) (t : unitInterval) (v : S d)
    (h : leftJoinSlice d hd e x = TopologicalJoin.mk e t v) :
    (t : ℝ) ≤ 1 / 2 := by
  have hb : joinBoundary d hd (TopologicalJoin.mk e t v) =
      leftBoundaryPoint d e x := by
    rw [← h]
    exact joinBoundary_leftJoinSlice d hd e x
  exact (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_leftFace_iff
    d (by omega) e v t).mp (by
      rw [hb]
      exact ⟨e.property, x.property⟩)

/-- The first-projection reference slice lands in the upper closed
suspension hemisphere. -/
theorem rightProjection_mem_upperHemisphere (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    rightFixedSliceTarget d hd (firstProjection d) e x ∈
      upperTargetHemisphere d hd := by
  obtain ⟨u, t, h⟩ := rightJoinSlice_exists_fixed_rep d hd e x
  have ht := rightJoinSlice_time_ge_half d hd e x u t h
  change (1 / 2 : ℝ) ≤
    ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((targetHomeo d hd).symm
        (rightFixedSliceTarget d hd (firstProjection d) e x)) : unitInterval) : ℝ)
  rw [rightFixedSliceTarget_eq_toSuspension, (targetHomeo d hd).symm_apply_apply,
    h, StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_toSuspension]
  simpa only [StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime_mk] using ht

/-- The second-projection reference slice lands in the lower closed
suspension hemisphere. -/
theorem leftProjection_mem_lowerHemisphere (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    leftFixedSliceTarget d hd (secondProjection d) e x ∈
      lowerTargetHemisphere d hd := by
  obtain ⟨t, v, h⟩ := leftJoinSlice_exists_fixed_rep d hd e x
  have ht := leftJoinSlice_time_le_half d hd e x t v h
  change ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((targetHomeo d hd).symm
      (leftFixedSliceTarget d hd (secondProjection d) e x)) : unitInterval) : ℝ) ≤ 1 / 2
  rw [leftFixedSliceTarget_eq_toSuspension, (targetHomeo d hd).symm_apply_apply,
    h, StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_toSuspension]
  simpa only [StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime_mk] using ht

/-- The first-projection reference slice as a map to the closed upper
hemisphere. -/
def rightProjectionUpperMap (d : ℕ) (hd : 1 < d) (e : S d) :
    C(D d, upperTargetHemisphere d hd) := by
  refine ⟨fun x => ⟨rightFixedSliceTarget d hd (firstProjection d) e x,
    rightProjection_mem_upperHemisphere d hd e x⟩, ?_⟩
  apply Continuous.subtype_mk
  exact (rightFixedSliceTarget d hd (firstProjection d) e).continuous

/-- The second-projection reference slice as a map to the closed lower
hemisphere. -/
def leftProjectionLowerMap (d : ℕ) (hd : 1 < d) (e : S d) :
    C(D d, lowerTargetHemisphere d hd) := by
  refine ⟨fun x => ⟨leftFixedSliceTarget d hd (secondProjection d) e x,
    leftProjection_mem_lowerHemisphere d hd e x⟩, ?_⟩
  apply Continuous.subtype_mk
  exact (leftFixedSliceTarget d hd (secondProjection d) e).continuous

/-- Equal suspension points away from the lower endpoint give equal
fixed-right join points. -/
private theorem fixedRightJoin_eq_of_susp_eq (d : ℕ) (e u u' : S d)
    (t t' : unitInterval) (ht : (1 / 2 : ℝ) ≤ t)
    (h : Suspension.mk t u = Suspension.mk t' u') :
    TopologicalJoin.mk u t e = TopologicalJoin.mk u' t' e := by
  have hs : Suspension.sphereRepresentative (t, u) =
      Suspension.sphereRepresentative (t', u') := by
    have hh := congrArg (Suspension.sphereMap (E := E d)) h
    simpa only [Suspension.sphereMap_mk] using hh
  obtain ⟨heq, hc⟩ := Suspension.sphereRepresentative_eq_imp_rel (t, u) (t', u') hs
  rcases hc with h0 | h1 | hu
  · have ht0 : (t : ℝ) = 0 := congrArg Subtype.val h0
    exfalso
    linarith
  · exact Quot.sound ⟨heq, Or.inl h1, Or.inr rfl⟩
  · exact Quot.sound ⟨heq, Or.inr hu, Or.inr rfl⟩

/-- Equal suspension points away from the upper endpoint give equal
fixed-left join points. -/
private theorem fixedLeftJoin_eq_of_susp_eq (d : ℕ) (e u u' : S d)
    (t t' : unitInterval) (ht : (t : ℝ) ≤ 1 / 2)
    (h : Suspension.mk t u = Suspension.mk t' u') :
    TopologicalJoin.mk e t u = TopologicalJoin.mk e t' u' := by
  have hs : Suspension.sphereRepresentative (t, u) =
      Suspension.sphereRepresentative (t', u') := by
    have hh := congrArg (Suspension.sphereMap (E := E d)) h
    simpa only [Suspension.sphereMap_mk] using hh
  obtain ⟨heq, hc⟩ := Suspension.sphereRepresentative_eq_imp_rel (t, u) (t', u') hs
  rcases hc with h0 | h1 | hu
  · exact Quot.sound ⟨heq, Or.inr rfl, Or.inl h0⟩
  · have ht1 : (t : ℝ) = 1 := congrArg Subtype.val h1
    exfalso
    linarith
  · exact Quot.sound ⟨heq, Or.inr rfl, Or.inr hu⟩

/-- The first-projection reference slice is one-to-one on the whole disk. -/
theorem rightProjectionUpperMap_injective (d : ℕ) (hd : 1 < d) (e : S d) :
    Function.Injective (rightProjectionUpperMap d hd e) := by
  intro x x' hxx'
  obtain ⟨u, t, hx⟩ := rightJoinSlice_exists_fixed_rep d hd e x
  obtain ⟨u', t', hx'⟩ := rightJoinSlice_exists_fixed_rep d hd e x'
  have ht := rightJoinSlice_time_ge_half d hd e x u t hx
  have hs : Suspension.mk t u = Suspension.mk t' u' := by
    have hh := congrArg (targetHomeo d hd).symm (congrArg Subtype.val hxx')
    change (targetHomeo d hd).symm
      (rightFixedSliceTarget d hd (firstProjection d) e x) =
      (targetHomeo d hd).symm
        (rightFixedSliceTarget d hd (firstProjection d) e x') at hh
    simp only [rightFixedSliceTarget_eq_toSuspension, hx, hx',
      (targetHomeo d hd).symm_apply_apply] at hh
    change Suspension.mk t u = Suspension.mk t' u' at hh
    exact hh
  have hj := fixedRightJoin_eq_of_susp_eq d e u u' t t' ht hs
  have hslice : rightJoinSlice d hd e x = rightJoinSlice d hd e x' := by
    rw [hx, hx']
    exact hj
  have hb := congrArg (joinBoundary d hd) hslice
  rw [joinBoundary_rightJoinSlice, joinBoundary_rightJoinSlice] at hb
  have hv := congrArg (fun b : B d => (b.1 : E d × E d).1) hb
  exact Subtype.ext hv

/-- The second-projection reference slice is one-to-one on the whole disk. -/
theorem leftProjectionLowerMap_injective (d : ℕ) (hd : 1 < d) (e : S d) :
    Function.Injective (leftProjectionLowerMap d hd e) := by
  intro x x' hxx'
  obtain ⟨t, u, hx⟩ := leftJoinSlice_exists_fixed_rep d hd e x
  obtain ⟨t', u', hx'⟩ := leftJoinSlice_exists_fixed_rep d hd e x'
  have ht := leftJoinSlice_time_le_half d hd e x t u hx
  have hs : Suspension.mk t u = Suspension.mk t' u' := by
    have hh := congrArg (targetHomeo d hd).symm (congrArg Subtype.val hxx')
    change (targetHomeo d hd).symm
      (leftFixedSliceTarget d hd (secondProjection d) e x) =
      (targetHomeo d hd).symm
        (leftFixedSliceTarget d hd (secondProjection d) e x') at hh
    simp only [leftFixedSliceTarget_eq_toSuspension, hx, hx',
      (targetHomeo d hd).symm_apply_apply] at hh
    change Suspension.mk t u = Suspension.mk t' u' at hh
    exact hh
  have hj := fixedLeftJoin_eq_of_susp_eq d e u u' t t' ht hs
  have hslice : leftJoinSlice d hd e x = leftJoinSlice d hd e x' := by
    rw [hx, hx']
    exact hj
  have hb := congrArg (joinBoundary d hd) hslice
  rw [joinBoundary_leftJoinSlice, joinBoundary_leftJoinSlice] at hb
  have hv := congrArg (fun b : B d => (b.1 : E d × E d).2) hb
  exact Subtype.ext hv

/-- The first-projection reference slice fills the whole closed upper
hemisphere. -/
theorem rightProjectionUpperMap_surjective (d : ℕ) (hd : 1 < d) (e : S d) :
    Function.Surjective (rightProjectionUpperMap d hd e) := by
  intro y
  obtain ⟨t, u, hz⟩ := Suspension.exists_rep ((targetHomeo d hd).symm y.1)
  have ht : (1 / 2 : ℝ) ≤ t := by
    have hy := y.2
    change (1 / 2 : ℝ) ≤
      ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        ((targetHomeo d hd).symm y.1) : unitInterval) : ℝ) at hy
    rw [hz] at hy
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using hy
  let z := TopologicalJoin.mk u t e
  have hright : ((joinBoundary d hd z : B d) : E d × E d) ∈ D d ×ˢ S d :=
    (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_rightFace_iff
      d (by omega) u e t).mpr ht
  let x : D d := ⟨((joinBoundary d hd z : B d) : E d × E d).1, hright.1⟩
  have hb : joinBoundary d hd z = rightBoundaryPoint d e x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_right_snd
        d (by omega) u e t ht
  have hx : rightJoinSlice d hd e x = z := by
    apply (joinBoundary d hd).injective
    rw [joinBoundary_rightJoinSlice]
    exact hb.symm
  refine ⟨x, ?_⟩
  apply Subtype.ext
  change rightFixedSliceTarget d hd (firstProjection d) e x = y.1
  rw [rightFixedSliceTarget_eq_toSuspension, hx]
  change targetHomeo d hd (Suspension.mk t u) = y.1
  rw [← hz]
  exact (targetHomeo d hd).apply_symm_apply y.1

/-- The second-projection reference slice fills the whole closed lower
hemisphere. -/
theorem leftProjectionLowerMap_surjective (d : ℕ) (hd : 1 < d) (e : S d) :
    Function.Surjective (leftProjectionLowerMap d hd e) := by
  intro y
  obtain ⟨t, u, hz⟩ := Suspension.exists_rep ((targetHomeo d hd).symm y.1)
  have ht : (t : ℝ) ≤ 1 / 2 := by
    have hy := y.2
    change ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((targetHomeo d hd).symm y.1) : unitInterval) : ℝ) ≤ 1 / 2 at hy
    rw [hz] at hy
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using hy
  let z := TopologicalJoin.mk e t u
  have hleft : ((joinBoundary d hd z : B d) : E d × E d) ∈ S d ×ˢ D d :=
    (StableAdams.SphereKTheory.HopfProductDiskFaceReverse.joinBoundary_mk_mem_leftFace_iff
      d (by omega) e u t).mpr ht
  let x : D d := ⟨((joinBoundary d hd z : B d) : E d × E d).2, hleft.2⟩
  have hb : joinBoundary d hd z = leftBoundaryPoint d e x := by
    apply Subtype.ext
    apply Prod.ext
    · exact StableAdams.SphereKTheory.ProductDiskBoundaryJoinFaces.joinBoundary_mk_left_fst
        d (by omega) e u t ht
    · rfl
  have hx : leftJoinSlice d hd e x = z := by
    apply (joinBoundary d hd).injective
    rw [joinBoundary_leftJoinSlice]
    exact hb.symm
  refine ⟨x, ?_⟩
  apply Subtype.ext
  change leftFixedSliceTarget d hd (secondProjection d) e x = y.1
  rw [leftFixedSliceTarget_eq_toSuspension, hx]
  change targetHomeo d hd (Suspension.mk t u) = y.1
  rw [← hz]
  exact (targetHomeo d hd).apply_symm_apply y.1

/-- The right reference slice is a homeomorphism from the disk to the
closed upper hemisphere. -/
def rightProjectionUpperHomeomorph (d : ℕ) (hd : 1 < d) (e : S d) :
    D d ≃ₜ upperTargetHemisphere d hd := by
  let f := rightProjectionUpperMap d hd e
  let q : D d ≃ upperTargetHemisphere d hd :=
    Equiv.ofBijective f ⟨rightProjectionUpperMap_injective d hd e,
      rightProjectionUpperMap_surjective d hd e⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := q) f.continuous

/-- The left reference slice is a homeomorphism from the disk to the
closed lower hemisphere. -/
def leftProjectionLowerHomeomorph (d : ℕ) (hd : 1 < d) (e : S d) :
    D d ≃ₜ lowerTargetHemisphere d hd := by
  let f := leftProjectionLowerMap d hd e
  let q : D d ≃ lowerTargetHemisphere d hd :=
    Equiv.ofBijective f ⟨leftProjectionLowerMap_injective d hd e,
      leftProjectionLowerMap_surjective d hd e⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := q) f.continuous

/-- The exact equator is covered by the sphere boundary of the first
projection reference disk. -/
theorem targetEquator_mem_rightProjection_boundary (d : ℕ) (hd : 1 < d)
    (e : S d) {y : target d} (hy : y ∈ targetEquator d hd) :
    ∃ x : S d,
      rightFixedSliceTarget d hd (firstProjection d) e (sphereEmbedding d x) = y := by
  obtain ⟨t, u, hz⟩ := Suspension.exists_rep ((targetHomeo d hd).symm y)
  have ht : t = StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime := by
    have hh := hy
    change StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((targetHomeo d hd).symm y) = StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime at hh
    rw [hz] at hh
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using hh
  refine ⟨u, ?_⟩
  rw [rightFixedSliceTarget_boundary]
  change targetHomeo d hd
    (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u) = y
  rw [← ht, ← hz]
  exact (targetHomeo d hd).apply_symm_apply y

/-- The first reference homeomorphism carries precisely the disk boundary
to the target equator. -/
theorem rightProjection_upper_boundary_iff (d : ℕ) (hd : 1 < d)
    (e : S d) (x : D d) :
    x ∈ sphereInDisk d ↔
      (rightProjectionUpperHomeomorph d hd e x).1 ∈ targetEquator d hd := by
  constructor
  · intro hx
    let u : S d := ⟨(x : E d), hx⟩
    have hx' : sphereEmbedding d u = x := Subtype.ext rfl
    rw [← hx']
    change rightFixedSliceTarget d hd (firstProjection d) e (sphereEmbedding d u) ∈
      targetEquator d hd
    rw [rightFixedSliceTarget_boundary]
    change StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((targetHomeo d hd).symm
        (targetHomeo d hd (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u))) =
      StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime
    rw [(targetHomeo d hd).symm_apply_apply]
    rfl
  · intro hy
    obtain ⟨u, hu⟩ := targetEquator_mem_rightProjection_boundary d hd e hy
    have heq : rightProjectionUpperHomeomorph d hd e x =
        rightProjectionUpperHomeomorph d hd e (sphereEmbedding d u) := by
      apply Subtype.ext
      exact hu.symm
    have hx := (rightProjectionUpperHomeomorph d hd e).injective heq
    rw [hx]
    exact u.property

end StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere

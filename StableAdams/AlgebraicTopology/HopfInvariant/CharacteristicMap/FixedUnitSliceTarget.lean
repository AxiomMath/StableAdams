module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.FixedUnitSlice

import all TauCeti.Topology.Category.TopPair
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.MappingCone.BaseEmbedding
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Fixed-unit slices through the exact target sphere and cone bands

Each fixed-coordinate characteristic disk lies in the embedded cone base.
It therefore has a unique target-sphere map. Its boundary is the equatorial
multiplication restriction, so the right-fixed slice is a map relative to
the lower open target band and the left-fixed slice is relative to the upper
open target band. Composing with base inclusion recovers the checked
characteristic slice in each cone-band pair.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfProductDiskUnitSliceTarget

open StableAdams.SphereKTheory.ProductDiskCharacteristic
open StableAdams.SphereKTheory.HopfProductDiskUnitSlices
open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.DiskRelativeTop

private abbrev f (d : ℕ) (hd : 1 < d) (μ : C(S d × S d, S d)) :=
  StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactJoinHopfMap d hd μ

/-- The fixed-right characteristic disk, as a map into the embedded base. -/
def rightFixedSliceBase (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) :
    C(D d, Set.range (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ))) := by
  refine ⟨fun x => ⟨exactCharacteristicAmbient d hd μ (rightFixedSlice d e x), ?_⟩, ?_⟩
  · rcases exactCharacteristic_rightFixedSlice_mem_upper d hd μ e x with
      ⟨y, hy, hxy⟩
    exact ⟨y, hxy⟩
  · apply Continuous.subtype_mk
    exact (exactCharacteristicAmbient d hd μ).hom.continuous.comp
      (rightFixedSlice d e).continuous

/-- The fixed-left characteristic disk, as a map into the embedded base. -/
def leftFixedSliceBase (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) :
    C(D d, Set.range (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ))) := by
  refine ⟨fun x => ⟨exactCharacteristicAmbient d hd μ (leftFixedSlice d e x), ?_⟩, ?_⟩
  · rcases exactCharacteristic_leftFixedSlice_mem_lower d hd μ e x with
      ⟨y, hy, hxy⟩
    exact ⟨y, hxy⟩
  · apply Continuous.subtype_mk
    exact (exactCharacteristicAmbient d hd μ).hom.continuous.comp
      (leftFixedSlice d e).continuous

private def baseInverseMap (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) :
    C(Set.range (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ)),
      StableAdams.SphereKTheory.SphereCohomology.Sphere d) :=
  ⟨(StableAdams.SphereKTheory.TopologicalMappingCone.baseHomeomorphImage (f d hd μ)).symm,
    (StableAdams.SphereKTheory.TopologicalMappingCone.baseHomeomorphImage (f d hd μ)).symm.continuous⟩

/-- The unique target-sphere map underlying the fixed-right slice. -/
def rightFixedSliceTarget (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) :
    C(D d, StableAdams.SphereKTheory.SphereCohomology.Sphere d) :=
  (baseInverseMap d hd μ).comp (rightFixedSliceBase d hd μ e)

/-- The unique target-sphere map underlying the fixed-left slice. -/
def leftFixedSliceTarget (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) :
    C(D d, StableAdams.SphereKTheory.SphereCohomology.Sphere d) :=
  (baseInverseMap d hd μ).comp (leftFixedSliceBase d hd μ e)

/-- Including the target-sphere right slice in the cone gives exactly the
checked characteristic map on that disk. -/
theorem base_rightFixedSliceTarget (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) (x : D d) :
    StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ)
        (rightFixedSliceTarget d hd μ e x) =
      exactCharacteristicAmbient d hd μ (rightFixedSlice d e x) := by
  have h := (StableAdams.SphereKTheory.TopologicalMappingCone.baseHomeomorphImage (f d hd μ)).apply_symm_apply
    (rightFixedSliceBase d hd μ e x)
  have h' := congrArg Subtype.val h
  change (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ))
      (rightFixedSliceTarget d hd μ e x) =
      exactCharacteristicAmbient d hd μ (rightFixedSlice d e x) at h'
  exact h'

/-- Including the target-sphere left slice in the cone gives exactly the
checked characteristic map on that disk. -/
theorem base_leftFixedSliceTarget (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) (x : D d) :
    StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ)
        (leftFixedSliceTarget d hd μ e x) =
      exactCharacteristicAmbient d hd μ (leftFixedSlice d e x) := by
  have h := (StableAdams.SphereKTheory.TopologicalMappingCone.baseHomeomorphImage (f d hd μ)).apply_symm_apply
    (leftFixedSliceBase d hd μ e x)
  have h' := congrArg Subtype.val h
  change (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ))
      (leftFixedSliceTarget d hd μ e x) =
      exactCharacteristicAmbient d hd μ (leftFixedSlice d e x) at h'
  exact h'

/-- The fixed-right target disk has the equatorial right-multiplication
restriction on its sphere boundary. -/
theorem rightFixedSliceTarget_boundary (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e x : S d) :
    rightFixedSliceTarget d hd μ e (sphereEmbedding d x) =
      StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
        (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime (μ (x, e))) := by
  apply StableAdams.SphereKTheory.TopologicalMappingCone.Relative.base_injective (f d hd μ)
  rw [base_rightFixedSliceTarget,
    exactCharacteristic_rightFixedSlice_boundary]

end StableAdams.SphereKTheory.HopfProductDiskUnitSliceTarget

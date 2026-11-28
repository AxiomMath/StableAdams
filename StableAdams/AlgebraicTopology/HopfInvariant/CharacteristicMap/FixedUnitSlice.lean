module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.DiskSpherePair

import all TauCeti.Topology.Category.TopPair
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.HemispherePairs
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fixed-unit disk slices of the product-disk characteristic map

Fixing one product-disk coordinate at a boundary point puts the whole disk
slice in the opposite boundary face. Its sphere boundary lies at the shared
corner, where the exact Hopf attaching map evaluates the corresponding
restriction of multiplication. These are literal maps of disk pairs.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfProductDiskUnitSlices

open StableAdams.SphereKTheory.ProductDiskCharacteristic
open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.DiskRelativeTop

/-- Vary the first disk coordinate while holding the second at `e`. -/
def rightFixedSlice (d : ℕ) (e : S d) : C(D d, D d × D d) :=
  (ContinuousMap.id (D d)).prodMk
    (ContinuousMap.const (D d) (sphereEmbedding d e))

/-- Vary the second disk coordinate while holding the first at `e`. -/
def leftFixedSlice (d : ℕ) (e : S d) : C(D d, D d × D d) :=
  (ContinuousMap.const (D d) (sphereEmbedding d e)).prodMk
    (ContinuousMap.id (D d))

/-- The whole fixed-right slice lies in the opposite, second disk face. -/
theorem rightFixedSlice_mem_rightFace (d : ℕ) (e : S d) (x : D d) :
    rightFixedSlice d e x ∈ rightDiskFace d := by
  change ((sphereEmbedding d e : D d) : E d) ∈ S d
  exact e.property

/-- The whole fixed-left slice lies in the opposite, first disk face. -/
theorem leftFixedSlice_mem_leftFace (d : ℕ) (e : S d) (x : D d) :
    leftFixedSlice d e x ∈ leftDiskFace d := by
  change ((sphereEmbedding d e : D d) : E d) ∈ S d
  exact e.property

/-- The boundary of the fixed-right disk slice is the literal shared corner. -/
theorem rightFixedSlice_boundary (d : ℕ) (e x : S d) :
    rightFixedSlice d e (sphereEmbedding d x) =
      boundaryEmbedding d (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.corner d x e) := by
  apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- The fixed-right slice lands in the upper target base hemisphere. -/
theorem exactCharacteristic_rightFixedSlice_mem_upper (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) (x : D d) :
    exactCharacteristicAmbient d hd μ (rightFixedSlice d e x) ∈
      upperConeBase d hd μ :=
  exactCharacteristicAmbient_rightFace d hd μ _
    (rightFixedSlice_mem_rightFace d e x)

/-- The fixed-left slice lands in the lower target base hemisphere. -/
theorem exactCharacteristic_leftFixedSlice_mem_lower (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e : S d) (x : D d) :
    exactCharacteristicAmbient d hd μ (leftFixedSlice d e x) ∈
      lowerConeBase d hd μ :=
  exactCharacteristicAmbient_leftFace d hd μ _
    (leftFixedSlice_mem_leftFace d e x)

/-- On its boundary, the fixed-right slice evaluates `μ(x,e)` at suspension
time one half in the exact Hopf cone base. -/
theorem exactCharacteristic_rightFixedSlice_boundary (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (e x : S d) :
    exactCharacteristicAmbient d hd μ (rightFixedSlice d e (sphereEmbedding d x)) =
      StableAdams.SphereKTheory.TopologicalMappingCone.base
        (StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactJoinHopfMap d hd μ)
        (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
          (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime (μ (x, e)))) := by
  rw [rightFixedSlice_boundary, exactCharacteristicAmbient_boundary,
    StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap_corner]

end StableAdams.SphereKTheory.HopfProductDiskUnitSlices

module


import all TauCeti.Topology.Category.TopPair
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProductDisk
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal disk and sphere as an identity-cone pair

Radial coordinates identify the closed Euclidean disk with the mapping
cone of the identity on its boundary sphere.  This file records the pair
homeomorphism needed for integral relative cohomology.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.DiskRelativeTop

open StableAdams.SphereKTheory.ProductDiskCharacteristic

/-- The literal sphere included in the literal closed disk. -/
def sphereEmbedding (d : ℕ) (x : S d) : D d :=
  ⟨(x : E d), Metric.sphere_subset_closedBall x.property⟩

@[simp] theorem sphereEmbedding_coe (d : ℕ) (x : S d) :
    ((sphereEmbedding d x : D d) : E d) = x := rfl

end StableAdams.SphereKTheory.DiskRelativeTop

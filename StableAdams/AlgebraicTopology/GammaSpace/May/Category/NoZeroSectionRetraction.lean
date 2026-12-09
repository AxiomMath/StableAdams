module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# No natural retraction onto the zero section, without grade preservation

The zero section of May's category consists of the objects whose singleton values are basepoints
(of any grade). Suppose `ρ₂` on objects of `𝒜(2)` lands in the zero section and commutes with the
transposition, and `ρ₁` on `𝒜(1)` fixes the zero section and commutes with `ρ₂` along the fold map
`{0, 1, 2} → {0, 1}`, `1, 2 ↦ 1` — as any retraction natural for pointed finite-set maps does. The
source object `a₀ = (0, 0; 1)` is transposition fixed, so `b = ρ₂ a₀` is fixed; hence its two
singletons are equal, of a common grade `m`. If `m = 1`, `b` is a fixed zero-section object of grades
`(1, 1)`, impossible. Otherwise fold: `fold^* a₀` has singleton `a₀_{12}`, the point of grade `2`, which
lies in the zero section and is fixed by `ρ₁`, while `fold^* b` has singleton `b_{12}` of grade `2m`.
-/

open CategoryTheory

namespace StableAdams.SectionedFibrationClassification

namespace ShuffleExample


/-! ### The example in the CGWH convention, and non-constant symmetry labels -/

instance (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] : UCompactlyGeneratedSpace.{0} Y :=
  ⟨fun _ _ => isOpen_discrete _⟩

end ShuffleExample

end StableAdams.SectionedFibrationClassification

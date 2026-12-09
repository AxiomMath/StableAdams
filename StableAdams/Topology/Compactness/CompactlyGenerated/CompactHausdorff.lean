module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Compact Hausdorff spaces are compactly generated

`ucg_of_compact_t2`: a compact Hausdorff space is `UCompactlyGeneratedSpace` with probes in its own
universe.
-/

open CategoryTheory Opposite TopologicalSpace
open Topology

namespace StableAdams.SectionedFibrationClassification

namespace SingEnr

universe u

/-! ### Compact Hausdorff probes -/

/-- Compact Hausdorff spaces are compactly generated (with probes in their own universe). -/
lemma ucg_of_compact_t2 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    UCompactlyGeneratedSpace.{u} X :=
  uCompactlyGeneratedSpace_of_continuous_maps fun f h => by
    simpa using h (CompHaus.of X) (ContinuousMap.id X)

end SingEnr

end StableAdams.SectionedFibrationClassification

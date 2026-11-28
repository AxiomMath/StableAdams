module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Hausdorff CW spaces are compactly generated

Direct proof from the weak-topology axiom: closed cells are compact, so a set meeting every
compact set in a closed set meets every closed cell in a closed set.
-/

open Topology

namespace StableAdams.ArithmeticFractureSquare

/-- `hausdorff-cw-compactly-generated`: every Hausdorff space with a CW structure on the whole
space is compactly generated. -/
theorem compactlyGeneratedSpace_of_cwComplex_univ {X : Type*} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] : CompactlyGeneratedSpace X := by
  refine compactlyGeneratedSpace_of_isClosed_of_t2 fun s hs => ?_
  refine (Topology.CWComplex.closed (Set.univ : Set X) s (Set.subset_univ _)).mpr fun n j => ?_
  exact hs _ Topology.CWComplex.isCompact_closedCell

end StableAdams.ArithmeticFractureSquare

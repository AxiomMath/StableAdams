module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Path-connectedness of path components

Generic topology: the unit interval and every path component `pathComponent x` are path-connected
spaces (`pathConnectedSpace_unitInterval`, `pathConnectedSpace_pathComponent`), and the constant
map `0` lies on the boundary of every cube of positive dimension (`boundary_zero`).
-/

open CategoryTheory
open scoped Topology.Homotopy unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover

section Top

variable {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

instance pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)

instance pathConnectedSpace_pathComponent (x : X) : PathConnectedSpace (pathComponent x) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent

lemma boundary_zero (n : ℕ) : (fun _ => 0 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨0, Or.inl rfl⟩

end Top

end StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover

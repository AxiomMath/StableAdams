module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Exhaustiveness of the skeletal filtration

For a morphism `f : X ⟶ Y` of simplicial sets, every `N`-simplex of `X` lies in the stage
`fil f (N + 1)` of the skeletal filtration (`mem_fil_succ_self`); `fil_hfil` is this statement in
the form of the hypothesis of `FilteredCouple.ofSSet`.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

section Fil

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- Every `N`-simplex of `X` lies in the `(N + 1)`-st stage `fil f (N + 1)` of the skeletal
filtration. -/
theorem mem_fil_succ_self (N : ℕ) (x : X _⦋N⦌) : x ∈ (fil f (N + 1)).obj (op ⦋N⦌) :=
  mem_fil_of_lt f (Nat.lt_succ_self N) x

/-- The hypothesis `hfil` of `FilteredCouple.ofSSet` for the skeletal filtration `fil f`. -/
theorem fil_hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil f (N + 1)).obj (op ⦋N⦌) :=
  fun N x => mem_fil_succ_self f N x

end Fil

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

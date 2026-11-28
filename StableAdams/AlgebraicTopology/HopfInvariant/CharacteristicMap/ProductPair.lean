module

import all TauCeti.Topology.Category.TopPair
public import Mathlib.Topology.Category.TopPair
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The product pair for a relative external cup

The subspace is the literal union `(A × Y) ∪ (X × B)` in `X × Y`.
Keeping it as a topological pair is important: singular simplices in this
union need not lie in either slab separately.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.RelativeExternalCup

/-- The product of two spaces, using the ordinary product topology. -/
abbrev productSpace (X Y : TopCat.{0}) : TopCat.{0} := TopCat.of (X × Y)

/-- The first rectangular slab. -/
def leftSlab {X Y : TopCat.{0}} (A : Set X) (_B : Set Y) :
    Set (productSpace X Y) := { z | z.1 ∈ A }

/-- The second rectangular slab. -/
def rightSlab {X Y : TopCat.{0}} (_A : Set X) (B : Set Y) :
    Set (productSpace X Y) := { z | z.2 ∈ B }

/-- The literal union of the two rectangular slabs. -/
def boundary {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    Set (productSpace X Y) := leftSlab A B ∪ rightSlab A B

@[simp] theorem mem_boundary {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    (z : productSpace X Y) : z ∈ boundary A B ↔ z.1 ∈ A ∨ z.2 ∈ B := by
  rfl

/-- The target topological pair for the relative external product. -/
abbrev productPair {X Y : TopCat.{0}} (A : Set X) (B : Set Y) : TopPair.{0} :=
  TopPair.ofSubset (boundary A B)

end StableAdams.SphereKTheory.RelativeExternalCup

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.MetricSpace.Bounded


@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial Topology TensorProduct

namespace StableAdams.FreeSimplicialCovering

/-! ## Free modules as coproducts of copies of `ℤ` -/

/-! ## Free coverings of simplicial sets by simplicial `G`-sets -/

/-- The data of a *free covering* of a simplicial set `T` by a simplicial `G`-set `S`: a map
`q : S ⟶ T` of simplicial sets which, in every degree, is surjective, `G`-invariant, identifies
`T` with the orbit set of `S` (two simplices with the same image differ by an element of `G`), and
such that `G` acts freely on the simplices of `S`.  The prototype is the covering of the singular
simplicial set of `E/G` by that of `E` for a quotient covering map `E → E/G`. -/
structure SimplicialCovering (G : Type) [Group G] where
  /-- the simplicial `G`-set -/
  S : SimplicialObject (Action (Type) G)
  /-- the base simplicial set -/
  T : SSet.{0}
  /-- the covering map `S ⟶ T` -/
  q : S ⋙ Action.forget (Type) G ⟶ T
  /-- the covering map is surjective in every degree -/
  surj : ∀ n, Function.Surjective (q.app n)
  /-- two simplices with the same image differ by an element of `G` -/
  orbit : ∀ n (a b : (S.obj n).V), q.app n a = q.app n b → ∃ g : G, (S.obj n).ρ g a = b
  /-- the covering map is `G`-invariant -/
  inv : ∀ n (g : G) (a : (S.obj n).V), q.app n ((S.obj n).ρ g a) = q.app n a
  /-- the action of `G` on the simplices of `S` is free -/
  free : ∀ n (g : G) (a : (S.obj n).V), (S.obj n).ρ g a = a → g = 1

section Covering

variable {G : Type} [Group G] (c : SimplicialCovering G)

/-- The simplicial set underlying the simplicial `G`-set of a free covering. -/
abbrev SimplicialCovering.Sset : SSet.{0} := c.S ⋙ Action.forget (Type) G

/-- The simplicial `G`-representation `n ↦ ℤ[S_n]` of a free covering. -/
noncomputable abbrev SimplicialCovering.linS : SimplicialObject (Rep ℤ G) :=
  c.S ⋙ Rep.linearization ℤ G

end Covering

/-! ## Projective resolution and the comparison with group homology -/

end StableAdams.FreeSimplicialCovering

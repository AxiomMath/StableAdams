module

public import Mathlib.AlgebraicTopology.SingularSet
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization `|Δ⁰|` is a point

`pt0_eq`: any two points of the realization of `Δ[0]` are equal.
-/

noncomputable section

open CategoryTheory Limits Simplicial MonoidalCategory
open scoped unitInterval Topology Topology.Homotopy
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottSq

theorem pt0_eq (a b : SSet.toTop.obj (Δ[0] : SSet.{0})) : a = b := by
  obtain ⟨a', rfl⟩ := (stdSimplexHomeo 0).surjective a
  obtain ⟨b', rfl⟩ := (stdSimplexHomeo 0).surjective b
  rw [Subsingleton.elim a' b']

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottSq

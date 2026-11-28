module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the one-factor GL zero section

At one factor, zero support fixes every object coordinate and there are no higher
coordinates. The actual May bridge identifies its components with those of the
literal topological GL zero section; no assertion about higher homotopy is made.
-/

open CategoryTheory Opposite Simplicial Topology
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- A simplicial set with at most one vertex has at most one connected component. -/
theorem piZero_subsingleton_of_vertices (X : SSet.{u}) (hX : Subsingleton (X _⦋0⦌)) :
    Subsingleton X.π₀ := by
  let _ :=hX
  exact SSet.π₀.mk_surjective.subsingleton

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

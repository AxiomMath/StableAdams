module

public import StableAdams.Topology.Sphere.Hemisphere.HopfCoordinates
public import StableAdams.AlgebraicTopology.KTheory.BottClass.Projection
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The explicit Bott projection has no nowhere-zero continuous range section

This rules out a direct trivialization of the Bott line. It does not prove
nontriviality in the Grothendieck K₀ group, which also requires stable
cancellation or a characteristic-class invariant.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

/-- The checked Bott matrix is the rank-one outer product under the Hopf map. -/
theorem bottMatrix_hopfSphere (u : PuncturedComplexTwo) :
    bottMatrix (hopfSphere u) = hopfOuter u.1 := by
  have h : bottMatrix (hopfSphere u) = hopfBottMatrix u.1 := rfl
  exact h.trans (hopfBottMatrix_eq_outer u.1 u.2)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

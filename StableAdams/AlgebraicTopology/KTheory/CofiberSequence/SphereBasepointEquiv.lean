module

public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.BasepointIndependence
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Canonically pointed sphere Bott premises for the genuine mapping cone

Positive-dimensional Euclidean spheres are preconnected. The checked
projection-cycle rank theorem then makes reduced K₀ independent of the
chosen sphere point, allowing all four Bott premises to use `spherePoint`.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

private theorem spherePreconnected (q : ℕ) (hq : 0 < q) :
    PreconnectedSpace (Sphere q) := by
  apply Subtype.preconnectedSpace
  apply isPreconnected_sphere
  exact Module.one_lt_rank_of_one_lt_finrank (by
    simpa using Nat.succ_lt_succ hq)

/-- Reduced K₀ on a positive-dimensional literal Euclidean sphere is
independent of the selected sphere point. -/
def sphereReducedKZeroBasepointEquiv (q : ℕ) (hq : 0 < q)
    (x y : Sphere q) :
    ReducedKZeroSpace (Sphere q) x ≃+ ReducedKZeroSpace (Sphere q) y := by
  letI : PreconnectedSpace (Sphere q) := spherePreconnected q hq
  exact ReducedKZeroSpace.basepointEquiv x y

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

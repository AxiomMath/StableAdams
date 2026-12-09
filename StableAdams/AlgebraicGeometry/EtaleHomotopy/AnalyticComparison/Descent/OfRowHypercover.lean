module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowReduction
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonTower
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic descent from the analytic row hypercovering property

The topological input is `HyperDescent.isWeak_singAug_hypercover`. The remaining
input is explicit: every analytified row `rowAug X V n` is a hypercovering by
local-section maps (`Cosk.IsHypercover`; étale surjections analytify to surjective local
homeomorphisms, and `ptFunctor` identifies the matching objects).

* **`analyticDescentWE_of_rowHypercover`**: `AnalyticDescentWE X` from that input.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- **Analytic descent from the analytic row hypercovering property.** -/
theorem analyticDescentWE_of_rowHypercover
    (hrow : ∀ (V : SimplicialRigidHypercover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ),
      Cosk.IsHypercover (rowAug X V n)) :
    AnalyticDescentWE X :=
  analyticDescentWE_of_rows X fun V n => HyperDescent.isWeak_singAug_hypercover (hrow V n)

end AnalyticMiddle

end StableAdams.EtaleHomotopyType

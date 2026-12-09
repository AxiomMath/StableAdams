module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.StageCriterion
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pointed
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal completed goals from the actual resolution-stage comparisons

For `X : SimplicialObject (Over SpecC)` with locally noetherian terms and a `ℂ`-point
`x₀` of `X_0` over `ℂ`, on `I_X = HRRₚ(X)` with `C = completionFunctor₀ p`:

* **`rhoGoal_of_stages`**: if every stage `(holim I_X).map η_s` of `R_p(analyticρh ℂ X)` is a weak
  equivalence, the literal `ρ` goal holds.
* **`compMidGoal_of_stages`**: the same for `compMid X`.

The Reedy fibrancy of the resolutions comes from the actual vertices:
* `shBase X x₀ hx₀ V` of `S_h(V)`, and its image under `ρ_V` in `π₀ diag V`;
* `μS_V (shBase V)` of the Čech singular object, and its image under `compMid_V`.

The stage hypotheses are explicit premises; they are not established here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization

section generic

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (p : ℕ) (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌)) (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)

include hx₀ in
/-- **The literal `ρ` goal from the actual resolution stages.** -/
theorem rhoGoal_of_stages
    (hs : ∀ s, SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (stageMap p (analyticρh ℂ X) s))) :
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))) :=
  completedHolim_of_stages_pointed p (analyticρh ℂ X) (fun V => shBase X x₀ hx₀ V)
    (fun V => ((analyticρh ℂ X).app V).app _ (shBase X x₀ hx₀ V)) hs

include hx₀ in
/-- **The literal `compMid` goal from the actual resolution stages.** -/
theorem compMidGoal_of_stages
    (hs : ∀ s, SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (stageMap p (compMid X) s))) :
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (compMid X) (completionFunctor₀ p))) :=
  completedHolim_of_stages_pointed p (compMid X) (fun V => ((μS X).app V).app _ (shBase X x₀ hx₀ V))
    (fun V => ((compMid X).app V).app _ (((μS X).app V).app _ (shBase X x₀ hx₀ V))) hs

end generic

end HolimTot

end StableAdams.EtaleHomotopyType

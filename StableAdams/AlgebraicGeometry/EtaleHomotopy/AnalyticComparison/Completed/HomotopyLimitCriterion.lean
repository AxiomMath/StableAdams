module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed `α` and `ρ` from the two literal completed-holim maps

On `I_X = HRRₚ(X)` with `C = completionFunctor₀ p`, the two literal maps are

* `(holim I_X).map (whiskerRight (analyticρh ℂ X) C)`;
* `(holim I_X).map (whiskerRight (compMid X) C)`.

Results:

* `alphaC_isWeak_of_compMidGoal`: if the second map is a weak equivalence, so is the completed `α`
  of Theorem 8.4, through `alphaC ≫ cechToMid = setToMid ≫ alphaMid` (`setToMid_alpha`) with the
  weak legs `setToMid` and `cechToMid`;
* `rhoShC_isWeak_of_rhoGoal`: the completed `ρ` is the first map.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace Completion

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization

section generic

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- **The completed `α` from the literal `compMid` goal.** -/
theorem alphaC_isWeak_of_compMidGoal
    (h : SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (compMid X) (completionFunctor₀ p)))) :
    SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) X) := by
  have hmid : SSetW.IsWeakEquivalence (alphaMid X (completionFunctor₀ p)) := h
  have h₂ : SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) X ≫
      SimplicialZigzag.cechToMid ℂ (completionFunctor₀ p) (Xs X)) := by
    rw [← setToMid_alpha]
    exact (setToMid_isWeak X _).comp hmid
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SimplicialZigzag.cechToMid_isWeakEquivalence' ℂ _ (completionFunctor₀ p)) h₂

omit [Fact p.Prime] in
/-- **The completed `ρ` is the literal `ρ` goal.** -/
theorem rhoShC_isWeak_of_rhoGoal
    (h : SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p)))) :
    SSetW.IsWeakEquivalence (rhoShC X (completionFunctor₀ p)) := h

end generic

end Completion

end StableAdams.EtaleHomotopyType

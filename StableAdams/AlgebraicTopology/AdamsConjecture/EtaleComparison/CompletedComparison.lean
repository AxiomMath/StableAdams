/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.EffacementBounded
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperGL
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.SingularCechModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.RigidNerve
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ComparisonTheorem
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.ComparisonOfEffacement
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unconditional completed analytic comparison on the paper models

`rdom_higherKilling_holds` gives killing at every prime in every degree (`higherKillingLe_holds`).
With the analytic finite-type homology theorem `finite_singX`, the comparison on the paper models
holds without hypotheses.

* `rhoShC_alphaC_{nEN,nSN,nDGL}_holds`: at every rank, grade and support (including rank zero and
  empty support), the actual completed Čech `alphaC` and the completed hypercover `rhoShC` are both
  weak equivalences (two separate conclusions; `alphaC` is not replaced by `rho`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization
 Generality Completion Pi0 HolimTot Artin

variable (p : ℕ) [Fact p.Prime]

/-- **Killing at `p` in every bounded range of degrees**, unconditionally. -/
theorem higherKillingLe_holds (N : ℕ) : HigherKillingLe p N :=
  higherKillingLe_of_higherKilling p rdom_higherKilling_holds N

section paper

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma RigidNerveEtaleComparison

set_option maxHeartbeats 4000000

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

theorem rhoShC_alphaC_nEN_holds :
    letI := isLocallyNoetherian_of_lft (nEN J S) (rigN_lft goodFactors_EN J S)
    SSetW.IsWeakEquivalence (rhoShC (nEN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nEN J S)) :=
  rhoShC_alphaC_of_killing_nEN p J S (higherKillingLe_holds p)

theorem rhoShC_alphaC_nSN_holds :
    letI := isLocallyNoetherian_of_lft (nSN J S) (rigN_lft goodFactors_SN J S)
    SSetW.IsWeakEquivalence (rhoShC (nSN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nSN J S)) :=
  rhoShC_alphaC_of_killing_nSN p J S (higherKillingLe_holds p)

theorem rhoShC_alphaC_nDGL_holds :
    letI := isLocallyNoetherian_of_lft (nDGL J S) (rigN_lft goodFactors_DGL J S)
    SSetW.IsWeakEquivalence (rhoShC (nDGL J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nDGL J S)) :=
  rhoShC_alphaC_of_killing_nDGL p J S (higherKillingLe_holds p)

end paper

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.ComparisonOfFiniteHomology
public import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.FiniteType
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic finite-homology input

`StableAdams.AnalyticFiniteHomology.finite_singX` inhabits `SingXFiniteSupplier p`
(`singXFiniteSupplier`). With it, the only premise of the comparison below is killing at `p`
(`∀ N, HigherKillingLe p N`).

Paper models, every rank, grade and subset: `rhoShC_alphaC_of_killing_{nEN,nSN,nDGL}`, the completed
hypercover `rhoShC` and the completed Čech `alphaC` are weak equivalences.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization
 Generality Completion Pi0

variable (p : ℕ) [Fact p.Prime]

/-- **`finite_singX` inhabits `SingXFiniteSupplier p`.** -/
theorem singXFiniteSupplier : SingXFiniteSupplier p :=
  fun X hL hC n => StableAdams.AnalyticFiniteHomology.finite_singX p X hL hC n

section paper

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma RigidNerveEtaleComparison

set_option maxHeartbeats 4000000

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

theorem rhoShC_alphaC_of_killing_nEN (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft (nEN J S) (rigN_lft goodFactors_EN J S)
    SSetW.IsWeakEquivalence (rhoShC (nEN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nEN J S)) :=
  rhoShC_alphaC_of_killing_supplier_nEN J S (singXFiniteSupplier p) hK

theorem rhoShC_alphaC_of_killing_nSN (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft (nSN J S) (rigN_lft goodFactors_SN J S)
    SSetW.IsWeakEquivalence (rhoShC (nSN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nSN J S)) :=
  rhoShC_alphaC_of_killing_supplier_nSN J S (singXFiniteSupplier p) hK

theorem rhoShC_alphaC_of_killing_nDGL (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft (nDGL J S) (rigN_lft goodFactors_DGL J S)
    SSetW.IsWeakEquivalence (rhoShC (nDGL J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nDGL J S)) :=
  rhoShC_alphaC_of_killing_supplier_nDGL J S (singXFiniteSupplier p) hK

end paper

end HolimTot

end StableAdams.EtaleHomotopyType

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperGL
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.SingularCechModel
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.RigidNerve
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.EffacementBounded
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.RigidCechType
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed comparison from killing at `p` and analytic finiteness

The completed hypercover `rhoShC` and the completed Čech `alphaC` are weak equivalences, from two
premises:

* killing at `p`, `∀ N, Pi0.HigherKillingLe p N`, which gives the field-coefficient comparison
  `ArtinComparisonHyp (ZMod p) X n` degreewise (`artin_of_killing`);
* the analytic finiteness `∀ n, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n)`.

Generic quasi-compact AF terms, unpointed: `rhoShC_alphaC_of_killing_finT_AF`.

Paper models, every rank, grade and subset (including `n = 0` and `S = ∅`):
`rhoShC_alphaC_of_killing_finT_nEN`, `_nSN`, `_nDGL`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization
 Generality Completion Pi0

section generic

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌)))
  (hA : ∀ (q : ℕ) (s : Finset ((Xs X).obj (op ⦋q⦌))),
    ∃ U : ((Xs X).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)
  (p : ℕ) [Fact p.Prime]

include hL in
/-- Killing at `p` gives the field-coefficient comparison in every degree. -/
theorem artin_of_killing (hK : ∀ N, HigherKillingLe p N) :
    letI := isLocallyNoetherian_of_lft X hL
    ∀ n, ArtinComparisonHyp (ZMod p) X n :=
  fun n => artinComparisonHyp_le_of_killingLe X hL (hK n) n le_rfl

include hL hC hA in
/-- **Theorem 8.4's completed `ρ` and `α`** from killing at `p` and the finiteness of
`H_*(singX)`, unpointed. -/
theorem rhoShC_alphaC_of_killing_finT_AF (hK : ∀ N, HigherKillingLe p N)
    (hT : ∀ n, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n)) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence (rhoShC X (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) X) :=
  rhoShC_alphaC_of_artin_finT_AF X hL hC hA p (artin_of_killing X hL p hK) hT

end generic

section paper

open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma RigidNerveEtaleComparison

set_option maxHeartbeats 4000000

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (p : ℕ) [Fact p.Prime]

/-- Completed `ρ`, `α` for `(E, N)` from killing at `p`. -/
theorem rhoShC_alphaC_of_killing_finT_nEN (hK : ∀ N, HigherKillingLe p N)
    (hT : ∀ m, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor (nEN J S)) m)) :
    letI := isLocallyNoetherian_of_lft (nEN J S) (rigN_lft goodFactors_EN J S)
    SSetW.IsWeakEquivalence (rhoShC (nEN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nEN J S)) :=
  rhoShC_alphaC_of_killing_finT_AF (nEN J S) (rigN_lft goodFactors_EN J S)
    (rigN_compact goodFactors_EN J S) (rigN_AF goodFactors_EN J S) p hK hT

/-- Completed `ρ`, `α` for `(S, N)` from killing at `p`. -/
theorem rhoShC_alphaC_of_killing_finT_nSN (hK : ∀ N, HigherKillingLe p N)
    (hT : ∀ m, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor (nSN J S)) m)) :
    letI := isLocallyNoetherian_of_lft (nSN J S) (rigN_lft goodFactors_SN J S)
    SSetW.IsWeakEquivalence (rhoShC (nSN J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nSN J S)) :=
  rhoShC_alphaC_of_killing_finT_AF (nSN J S) (rigN_lft goodFactors_SN J S)
    (rigN_compact goodFactors_SN J S) (rigN_AF goodFactors_SN J S) p hK hT

/-- Completed `ρ`, `α` for `(DGL, N)` from killing at `p`. -/
theorem rhoShC_alphaC_of_killing_finT_nDGL (hK : ∀ N, HigherKillingLe p N)
    (hT : ∀ m, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor (nDGL J S)) m)) :
    letI := isLocallyNoetherian_of_lft (nDGL J S) (rigN_lft goodFactors_DGL J S)
    SSetW.IsWeakEquivalence (rhoShC (nDGL J S) (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) (nDGL J S)) :=
  rhoShC_alphaC_of_killing_finT_AF (nDGL J S) (rigN_lft goodFactors_DGL J S)
    (rigN_compact goodFactors_DGL J S) (rigN_AF goodFactors_DGL J S) p hK hT

end paper

end HolimTot

end StableAdams.EtaleHomotopyType

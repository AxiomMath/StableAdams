/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyLimit
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.CompletedComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed Čech `alphaC` on the full nerves

For the paper's three factor systems (`fixedEN`, `fixedSN`, `fixedDGL` with `goodFactors_EN`,
`goodFactors_SN`, `goodFactors_DGL`), the object `(fullL P hP J).obj` of the full nerve
`fullL P hP J = rigL P hP J univ` is `nEN J univ`, `nSN J univ` or `nDGL J univ`.

* `alphaC_fullL_{EN,SN,DGL}`: the completed Čech `alphaC` is a weak equivalence on every full nerve,
  by `rhoShC_alphaC_{nEN,nSN,nDGL}_holds`.
-/

noncomputable section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory MonoidalClosed MonoidalCategory

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma GradedPermCat StrictPermCat StableAdams.ArithmeticFractureSquare.Totalization RigidNerveEtaleComparison

variable (p : ℕ) [Fact p.Prime]

theorem alphaC_fullL_EN {n : ℕ} (J : Fin n → ℕ) :
    SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p)
      (fullL fixedEN goodFactors_EN J).obj) :=
  (rhoShC_alphaC_nEN_holds p J Finset.univ).2

theorem alphaC_fullL_SN {n : ℕ} (J : Fin n → ℕ) :
    SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p)
      (fullL fixedSN goodFactors_SN J).obj) :=
  (rhoShC_alphaC_nSN_holds p J Finset.univ).2

theorem alphaC_fullL_DGL {n : ℕ} (J : Fin n → ℕ) :
    SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p)
      (fullL fixedDGL goodFactors_DGL J).obj) :=
  (rhoShC_alphaC_nDGL_holds p J Finset.univ).2

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.ConstantDiagram
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.CompletedComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere map `z` on the completed étale types of the rigid nerves

For `C = completionFunctor₀ p`, `Ét = etE0L ℂ C`, and `z = sphereZHom : (E, N) ⟶ (S, N)`:

* **`etZ_homL_weq_holds`**: `Ét(z)` is a weak equivalence on every actual rigid nerve `rigL J S`, every grade and
  support. Its inputs are the actual completed Čech `alphaC` on `nEN J S` and `nSN J S`
  (`rhoShC_alphaC_{nEN,nSN}_holds`) and the completed raw `β` (`betaRaw_weq_completion`), passed to
  `EtGamma.etZ_weq_of_inputs'`.

No inverse is taken and no hypothesis is added. `τ̃` is not claimed to be a weak equivalence here.
-/

noncomputable section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory HomotopicalAlgebra

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma GradedPermCat StrictPermCat StableAdams.ArithmeticFractureSquare.Totalization RigidNerveEtaleComparison Generality

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

set_option maxHeartbeats 4000000

variable (p : ℕ) [Fact p.Prime]

/-- **`Ét(z)` is a weak equivalence on every actual rigid nerve**, unconditionally. -/
theorem etZ_homL_weq_holds (n : ℕ) (J : Fin n → ℕ) (S : Finset (Fin n)) :
    WeakEquivalence ((etE0L ℂ (completionFunctor₀ p)).map
      (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S)) :=
  etZ_weq_of_inputs' ℂ (completionFunctor₀ p) (coefficientProps_completion p) ⟨RingHom.id ℂ⟩
    (fun _ J S _ =>
      letI := isLocallyNoetherian_of_lft (nEN J S) (rigN_lft goodFactors_EN J S)
      letI := isLocallyNoetherian_of_lft (nSN J S) (rigN_lft goodFactors_SN J S)
      ⟨(kq_weakEquivalence_iff _).2 (rhoShC_alphaC_nEN_holds p J S).2,
        (kq_weakEquivalence_iff _).2 (rhoShC_alphaC_nSN_holds p J S).2⟩)
    (fun _ _ _ _ => ⟨betaRaw_weq_completion p _, betaRaw_weq_completion p _⟩) n J S

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

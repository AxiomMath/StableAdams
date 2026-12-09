/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.StraightenedMapArrowChain
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.AlphaLegFullNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.SphereMap
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.MappingSpaceWeakEquivalence
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.AnalyticStraightenedMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.CompletedComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv

@[expose] public section

/-!
# The actual Étale inputs `ZWeak` and `AlphaWeak`

The Étale inputs `ZWeak (Ét_p-mapping functor)` and `AlphaWeak` of the three systems are provided
here by the proved analytic-paper comparison.

* **`zWeak_actual`**: `Ét(z)` is a weak equivalence on every actual rigid nerve of the paper's `(E, N) → (S, N)` map.
  It comes from `etZ_homL_weq_holds` (itself from the proved `rhoShC`/`alphaC` comparisons on `nEN J S`,
  `nSN J S`). The domain identification `(etF ⋙ ihom Kp).map (homRC …) = (etE0L).map (homL …)` holds by `rfl`.
* **`alphaWeak_SN_actual`**, **`alphaWeak_EN_actual`**, **`alphaWeak_DGL_actual`**: `α̃` is a weak equivalence on every
  full nerve `fullL P hP J` of the three systems. This comes from `alphaC_fullL_{SN,EN,DGL}` (the completed Čech
  `alphaC` on the corrected domain) through `EtaLift.alphaTilde_completion_isWeak`.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.PointNerve

namespace StableAdams.EtaleHomotopyType.Straighten

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kp" => etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)

/-- **The actual `z` input**: `Ét(z)` is weak on every actual rigid nerve. -/
theorem zWeak_actual : ZWeak (etF Cp ⋙ ihom Kp) := fun J S =>
  (kq_weakEquivalence_iff _).1 (StableAdams.EtaleHomotopyType.ConstructibleEffacement.etZ_homL_weq_holds p _ J S)

/-- **The actual `α̃` input for `(S, N)`.** -/
theorem alphaWeak_SN_actual : AlphaWeak p _ goodFactors_SN := fun J =>
  EtaLift.alphaTilde_completion_isWeak _ p (StableAdams.EtaleHomotopyType.ConstructibleEffacement.alphaC_fullL_SN p J)

/-- **The actual `α̃` input for `(E, N)`.** -/
theorem alphaWeak_EN_actual : AlphaWeak p _ goodFactors_EN := fun J =>
  EtaLift.alphaTilde_completion_isWeak _ p (StableAdams.EtaleHomotopyType.ConstructibleEffacement.alphaC_fullL_EN p J)

/-- **The actual `α̃` input for `(D, GL)`.** -/
theorem alphaWeak_DGL_actual : AlphaWeak p _ goodFactors_DGL := fun J =>
  EtaLift.alphaTilde_completion_isWeak _ p (StableAdams.EtaleHomotopyType.ConstructibleEffacement.alphaC_fullL_DGL p J)

variable {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hpq : p ≠ q)

end StableAdams.EtaleHomotopyType.Straighten

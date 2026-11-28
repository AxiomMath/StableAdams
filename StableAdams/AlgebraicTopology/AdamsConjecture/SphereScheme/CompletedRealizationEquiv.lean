module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GluedZigzag
import StableAdams.AlgebraicTopology.Completion.ModPHomotopyInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed-realization leg `hzR`

`singularAnalyticRealization (completionFunctor₀ p)` is, on the nose, `ulift ∘ completionFunctor₀ p ∘ Sing |·^{an}|`
(`RigidNerveEtaleComparison.singularAnalyticRealization`, `realMap`). Hence:

* **`zWeak_singularAnalyticRealization_completion`**: `ZWeak (singularAnalyticRealization (completionFunctor₀ p))` — for every `J`, `S` the actual
  image of `homRC goodFactors_EN goodFactors_SN (sphereZHom specC) J S` is
  `ulift (C_p^0 (Sing |z^{an}|))`, a weak equivalence: `Sing |z^{an}|` is weak (`weq_sing_real_z`),
  `completionFunctor₀ p` preserves weak equivalences (`completion₀_map_isWeakEquivalence`), and so does
  `ulift` (`isWeakEquivalence_ulift`);
* **`isEquiv_rigZ_singularAnalyticRealization_completion`** (`hzR`): `RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR)`
  for every prime `p` and all vertices, by `ModP.Et.isEquiv_rigZ`.

No weakness is assumed.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SimplicialSpaceRealization
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.HzR

variable (p : ℕ) [Fact p.Prime]

/-- **`ZWeak (singularAnalyticRealization (completionFunctor₀ p))`.** -/
theorem zWeak_singularAnalyticRealization_completion : ZWeak (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) :=
  fun J S => StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _
    (StableAdams.ArithmeticFractureSquare.BKCoefficient.completion₀_map_isWeakEquivalence p _
      (StableAdams.ArithmeticFractureSquare.PointNerve.weq_sing_real_z J S))

/-- **`hzR`**: the completed-realization `z` is an equivalence of Γ-spaces with rigid sections. -/
theorem isEquiv_rigZ_singularAnalyticRealization_completion (eR₁ eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) :
    RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR) :=
  isEquiv_rigZ (zWeak_singularAnalyticRealization_completion p) eR₁ eR

end StableAdams.ArithmeticFractureSquare.HzR

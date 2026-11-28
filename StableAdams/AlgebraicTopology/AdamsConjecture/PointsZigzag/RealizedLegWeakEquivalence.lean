module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GluedZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperNormalizer
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.SingRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularRealizationEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `ZWeak (singularAnalyticRealization 𝟭)`: the realization of the analytic rigid `z` is a weak equivalence

The premise `ZWeak (singularAnalyticRealization 𝟭)` (of the realization rows of `zigzag2`) says
that for every grading `J` and rigid subset `S` the map `ulift Sing |z^{an}| : ulift Sing |D_J^S(𝒟¹)^{an}| ⟶
ulift Sing |D_J^S(𝒮)^{an}|` is a weak equivalence. It holds: on the analytic rigid nerves of `(E, N)` and `(S, N)`,
both CGWH and proper (`isCGWH_nEN/nSN`, `isProper_nEN/nSN`), the comparison
`diag Sing ⟶ Sing |·|` is a weak equivalence (`singReal_weq`), it is natural in `z` (`singReal_z_natural`), and
`diag Sing (z^{an})` is a weak equivalence (`singZ_weq`); two-out-of-three gives `Sing |z^{an}|`, and `ulift`
preserves weak equivalences (`isWeakEquivalence_ulift`).

* **`weq_sing_real_z`**: `Sing |z^{an}|` is a weak equivalence;
* **`zWeak_singularAnalyticRealization_id`**: `ZWeak (singularAnalyticRealization 𝟭)`.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SimplicialSpaceRealization
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 8000000

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **`Sing |z^{an}|` is a weak equivalence** for every rigid nerve. -/
theorem weq_sing_real_z :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight (zNerve J S) ptFunctor)))) := by
  have h1 := singReal_weq (isCGWH_nEN J S) (isProper_nEN J S)
  have h2 := singReal_weq (isCGWH_nSN J S) (isProper_nSN J S)
  have hz : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap (Functor.whiskerRight (zNerve J S) ptFunctor))) :=
    singZ_weq J S (isCGWH_nEN J S) (isCGWH_nSN J S) (isProper_nEN J S) (isProper_nSN J S)
  have hR : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singReal (anSO (nEN J S)) ≫
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight (zNerve J S) ptFunctor)))) := by
    rw [singReal_z_natural J S]
    exact hz.comp h2
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right h1 hR

/-- **`ZWeak (singularAnalyticRealization 𝟭)`.** -/
theorem zWeak_singularAnalyticRealization_id : StableAdams.ArithmeticFractureSquare.ModP.Et.ZWeak (singularAnalyticRealization (𝟭 SSet.{0})) := fun J S =>
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (weq_sing_real_z J S)

end StableAdams.ArithmeticFractureSquare.PointNerve

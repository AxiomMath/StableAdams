module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperGL
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperNormalizer
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularRealizationEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The lifted-point row and the realization row

For the strict leg `real : L ⟶ R` (`realN`) from the lifted points to
`R = ulift C_p(Sing |X^{an}|)`, the topological model `𝓑𝓝^{top}(ℂ, ·)^_p`:

* `weq_realN_SN`, `weq_realN_EN`, `weq_realN_GL`: `real` is a weak equivalence on every normalized
  rigid section of `𝒮`, `𝒟¹`, `GL(𝒟)`, **unconditionally** (`realLeg_isWeak` on the CGWH proper
  rigid nerves);
* `isEquiv_zL`, `isEquiv_zR`: the backward legs `z` of the `L`- and `R`-rows are equivalences,
  derived from `z` on the topological row by two-out-of-three.
-/

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 4000000 in
theorem weq_realN_SN (eL : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from tS (realN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL eR).φ n I S) :=
  weq_etRigHom_φ goodFactors_SN _ _ eL eR _ (fun J S => realLeg_isWeak (nSN J S) p (isCGWH_nSN J S)
    (isProper_nSN J S)) n I S

set_option maxHeartbeats 4000000 in
theorem weq_realN_EN (eL : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from tEN (realN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL eR).φ n I S) :=
  weq_etRigHom_φ goodFactors_EN _ _ eL eR _ (fun J S => realLeg_isWeak (nEN J S) p (isCGWH_nEN J S)
    (isProper_nEN J S)) n I S

set_option maxHeartbeats 4000000 in
theorem weq_realN_GL (eL : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from tGL (realN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL eR).φ n I S) :=
  weq_etRigHom_φ goodFactors_DGL _ _ eL eR _ (fun J S => realLeg_isWeak (nDGL J S) p (isCGWH_nDGL J S)
    (isProper_nDGL J S)) n I S

section Rows

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) (eU : Vtx (ptsF (𝟭 SSet.{0})))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (e₁ eE : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

include hz hαS hαE v eS₁ eS e₁ eE eH₁ eH in
/-- **`z` on the lifted-point row is an equivalence.** -/
theorem isEquiv_zL : RigSObj.IsEquiv (rigZ (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL₁ eL) :=
  isEquiv_left_of_square (z_square (tgtN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL₁ eL eH₁ eH)
    (weq_rowTgtN p goodFactors_EN _ _ eL₁ eH₁) (isEquiv_zTop p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH)
    (weq_rowTgtN p goodFactors_SN _ _ eL eH)

include hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL in
/-- **`z` on the realization row is an equivalence.** -/
theorem isEquiv_zR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR) :=
  isEquiv_right_of_square (z_square (realN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL₁ eL eR₁ eR)
    (weq_realN_EN p eL₁ eR₁) (isEquiv_zL p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL)
    (weq_realN_SN p eL eR)

variable (n : ℕ) (I : Vec n)

end Rows

end StableAdams.ArithmeticFractureSquare.ModP.Et

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
public import StableAdams.AlgebraicTopology.Localization.Rationalization.PiTwoTorsionFree
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRow
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.ModelLadder
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.FiberHomologyMonoInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalGLSectionPiTwo
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.RationalHomologyEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section

namespace StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

private theorem rationalSectionWE {A B : RigSObj.{1}} (f : A ⟶ B)
    (hf : RigSObj.IsEquiv f) (n : ℕ) (J : Vec n) (S : RS n) :
    TopWE (rationalSourceRealization.obj ((A.X.sec n J).obj S))
      (rationalSourceRealization.obj ((B.X.sec n J).obj S)) :=
  TopWE.of_weq (rationalSourceSectionMap f n J S).hom
    (rationalSourceSectionMap_weak_of_isEquiv f hf n J S)

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv
    (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

include eS₁ v eH₁ eH eL₁ eL eR₁ eR e0 eT hz hαS hαE hpq hzR in
theorem hatAn_rationalGLSection_topWE
    (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (J : Vec n) (S : RS n) :
    TopWE (rationalSourceRealization.obj (((AdamsTop.hatAn p E eP eS eE e₁).X.sec n J).obj S))
      (rationalSourceRealization.obj (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec n J).obj S))) := by
  have a1 : RigSObj.IsEquiv (ladSEt p E eP eS₁ eS e₁ eE) :=
    isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _
      (isEquiv_zSet p hz hαS hαE eS₁ eS e₁ eE) (isEquiv_rigZ hz e₁ eE)
  have a2 : RigSObj.IsEquiv (ladSH p E eP eS₁ eS v eH₁ eH) :=
    isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _
      (isEquiv_zSet p hz hαS hαE eS₁ eS e₁ eE)
      (isEquiv_zTop p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH)
  have a3 : RigSObj.IsEquiv (ladLH p E eP eS v eH₁ eH eL₁ eL) :=
    isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _
      (isEquiv_zL p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL)
      (isEquiv_zTop p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH)
  have a4 : RigSObj.IsEquiv (ladLR p E eP eL₁ eL eR₁ eR) :=
    isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _
      (isEquiv_zL p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL)
      (isEquiv_zR p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL eR₁ eR)
  have a5 := isEquiv_ladCancel p E eL eR₁ eR hpq hzR
  have a6 := isEquiv_ladSrc p eL eR₁ eR hzR
  have a7 := isEquiv_ladZig2 p eL eR₁ eR e0 eT hzR
  have a8 := isEquiv_srcRow (unitTop p) eT eT₁ eR₁ eR hzT hzR
  have ht : TopWE _ _ := TopWE.of_weq
    (rationalKanSectionMap (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃) n J S).hom
    (rationalKanTauTop_weak eT₁ eT₃ n J S)
  exact (rationalSectionWE _ a1 n J S).symm.trans ((rationalSectionWE _ a2 n J S).trans
    ((rationalSectionWE _ a3 n J S).symm.trans ((rationalSectionWE _ a4 n J S).trans
    ((rationalSectionWE _ a5 n J S).trans ((rationalSectionWE _ a6 n J S).symm.trans
    ((rationalSectionWE _ a7 n J S).trans ((rationalSectionWE _ a8 n J S).symm.trans ht)))))))

include eS₁ v eH₁ eH eL₁ eL eR₁ eR e0 eT hz hαS hαE hpq hzR in
theorem hatAn_rationalSection_sc_piTwoTorsionFree
    (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (J : Vec n) (S : RS n) :
    let Z := rationalSourceRealization.obj (((AdamsTop.hatAn p E eP eS eE e₁).X.sec n J).obj S)
    SimplyConnectedSpace Z ∧ PiTwoTorsionFree Z := by
  exact (simplyConnected_piTwoTorsionFree_iff_of_topWE
    (hatAn_rationalGLSection_topWE p E eP eS₁ eS e₁ eE v eH₁ eH eL₁ eL eR₁ eR e0 eT hz
      hαS hαE hpq hzR eT₁ eT₃ hzT n J S)).mpr (rationalGLSection_sc_piTwoTorsionFree eT₃ n J S)

open StableAdams.EtaleHomotopyType.Straighten StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

/-- Simple connectivity and integral π₂ torsion-freeness hold after rational
completion of the actual marked analytic section, in every grade. -/
theorem markedHatAn_rationalSection_sc_piTwoTorsionFree (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (n : ℕ) (J : Vec n) (S : RS n) :
    let Z := rationalSourceRealization.obj (((AdamsTop.hatAn p (wittComplexEmbedding q)
      (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec n J).obj S)
    SimplyConnectedSpace Z ∧ PiTwoTorsionFree Z :=
  hatAn_rationalSection_sc_piTwoTorsionFree p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (canonicalPaperPoint p) (markH p) (markH p) (markL p) (markL p)
    (markR p) (markR p) mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    hpq (HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p)) analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id n J S

end StableAdams.RankOneFiberDegree

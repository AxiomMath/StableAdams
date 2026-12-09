module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.GLComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRow
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.RankOneLocalizationDetector

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace StableAdams.RankOneFiberDegree

open private enRationalSection_simplyConnected from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.GLComparison

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv
    (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR in
/-- The same selected arithmetic comparison ladder supplies the fibre
detector in every positive unary grade. -/
theorem selectedPositiveUnaryAFS_hasRationalFibreDetector (m : ℕ)
    (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) :
    HasAFSRationalFibreDetector (RP.{1} p) (2 * m + 2) (AdamsTop.kapAn p E eP eS eE e₁ e₃)
      1 (positiveAnalyticUnaryGrade m) rankOneSupport := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := fracture_square_pLocTop_noVtx p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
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
  let _ := enRationalSection_simplyConnected eT₁ eT₃ 1 (positiveAnalyticUnaryGrade m) (zeroRS 1)
  have d8 := actualPositiveUnaryPLocTop_hasAFSRationalFibreDetector p m eT eT₁ eT₃ eR₁ eR eR₃ hzT hzR
  have d7 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a8 h8
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mp d8
  have d6 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a7 h7
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mpr d7
  have d5 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a6 h6
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mp d6
  have d4 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a5 h5
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mpr d5
  have d3 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a4 h4
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mpr d4
  have d2 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a3 h3
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mp d3
  have d1 := (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a2 h2
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mpr d2
  exact (hasAFSRationalFibreDetector_iff (RP.{1} p) (2 * m + 2) _ _ _ a1 h1
    1 (positiveAnalyticUnaryGrade m) rankOneSupport).mp d1

end StableAdams.RankOneFiberDegree

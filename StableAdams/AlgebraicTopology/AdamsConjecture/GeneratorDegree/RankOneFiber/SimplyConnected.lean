module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity of the replaced base of the rank-one Adams fibre square

**`sc_RF_afs`**: for the `AdamsLadder` parameters (`p ≠ q`, `ZWeak`, the three `AlphaWeak`, `rigZ`
equivalence, `eT₁ eT₃`, `ZWeak` of `singularAnalyticRealization 𝟭`), every section of the RF base
`RF.obj (afsObj (kapAn …))` has simply connected realization. This base is `AdamsLadder.tildeB`,
and the statement is `tildeB_section_simplyConnected` at every grade.
-/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.RankOneFiberDegree

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneSC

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
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT in
/-- **The RF base is simply connected** (it is `tildeB`). -/
theorem sc_RF_afs {n : ℕ} (J : Vec n) (S : RS n) :
    SimplyConnectedSpace (SSet.toTop.obj (((RF.obj (afsObj (kapAn p E eP eS eE e₁ e₃))).X.sec n J).obj S)) :=
  tildeB_section_simplyConnected p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT J S

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneSC

module

public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.UnitHomologyIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Basic

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
set_option autoImplicit false

namespace StableAdams.RankOneFiberDegree

def rankOneGrade : Vec 1 := ⟨fun i => i.val, rfl⟩

def rankOneSupport : RS 1 := ⟨Finset.univ, Finset.mem_univ _⟩

theorem rankOneSupport_Sv : Sv rankOneSupport = Finset.univ := by
  ext t
  simp [Sv, rankOneSupport]

theorem rankOneSupport_zero : (zeroRS 1).carrier ⊆ rankOneSupport.carrier :=
  fun _ _ => Finset.mem_univ _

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

end StableAdams.RankOneFiberDegree

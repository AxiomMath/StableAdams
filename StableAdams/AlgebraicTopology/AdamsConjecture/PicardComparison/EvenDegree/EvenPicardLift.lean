module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.RangeFactorization
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.OmegaSpectrumLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.PicardMapEven
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev E (p : ℕ) [Fact p.Prime] :=
  PicardGamma.gamma (mayOperatorBarFirstProjection (singularLocalTwoSphere p))

private abbrev degreeMap (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :=
  sphereMayOperatorBarToPicard p h ≫ rankGamma p

theorem nativeMayRightLeg_allCoordinatesEven (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))
    (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : ((E p).obj.obj (FinPt.of n)).obj K) (i : Fin n) :
    IsEvenRank (Additive.toMul ((((degreeMap p h).hom.app (FinPt.of n)).app K).toFun x).1 i.succ) := by
  apply rankCoordinates_even_of_vertices (degreeMap p h) ?_ n K x i
  intro v
  have hv := nativeMayRightLeg_vertex_even p h v
  let t : RankVec (FinPt.of 1) := (((degreeMap p h).hom.app (FinPt.of 1)).app (op ⦋0⦌)).toFun v
  have e : picardRankValue p (((sphereMayOperatorBarToPicard p h).hom.app (FinPt.of 1)).app (op ⦋0⦌) v) =
      Additive.toMul (t.1 1) :=
    hmEval_rankVec t
  exact e ▸ hv

private theorem nativeMayRightLeg_doubleRange (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))
    (S : FinPt) (K : SimplexCategoryᵒᵖ) (x : ((E p).obj.obj S).obj K) :
    ∃ y, ((doubleGamma.hom.app S).app K).toFun y = (((degreeMap p h).hom.app S).app K).toFun x := by
  obtain ⟨n⟩ := S
  exact doubleGamma_app_range (n := n) (K := K) _ (nativeMayRightLeg_allCoordinatesEven p h n K x)

def sphereMayOperatorBarHalfRank (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    E p ⟶ rankGammaTarget :=
  gammaRangeFactor (degreeMap p h) doubleGamma doubleGamma_app_injective (nativeMayRightLeg_doubleRange p h)

theorem sphereMayOperatorBarHalfRank_square (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    sphereMayOperatorBarToPicard p h ≫ rankGamma p = sphereMayOperatorBarHalfRank p h ≫ doubleGamma :=
  (gammaRangeFactor_comp (degreeMap p h) doubleGamma doubleGamma_app_injective
    (nativeMayRightLeg_doubleRange p h)).symm

def originalMayEvenPicardLift (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    spQ (qFunctor.obj (nablaFunctor.obj (E p))) ⟶ evenPicard p :=
  evenPicardLift p (sphereMayOperatorBarToPicard p h) (sphereMayOperatorBarHalfRank p h) (sphereMayOperatorBarHalfRank_square p h)

end StableAdams.EvenPicardSpectrum.MayRectification

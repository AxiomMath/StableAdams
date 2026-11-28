module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.EvenRankTarget
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.ProductQuasiIso
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.McDuffSegalGroupCompletion StableAdams.McDuffSegalGroupCompletion.IntegralBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

abbrev strictEvenRankUnary : SSet.{1} :=
  (evalU (FinPt.of 1)).obj (strictEvenRankGamma p)

private abbrev rankVector := StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.Vec (Additive RankGroup) (FinPt.of 1)

private def rankIndex (v : rankVector) : ULift.{1} ℤ :=
  ⟨Multiplicative.toAdd (Additive.toMul (v.val 1)).down⟩

/-- Read the integral half-rank at the unique nonbase point of the unary target. -/
def strictEvenRankUnaryGrade (K : SimplexCategoryᵒᵖ)
    (x : (strictEvenRankUnary p).obj K) : ULift.{1} ℤ :=
  rankIndex (((evalU (FinPt.of 1)).map (strictEvenRankHalfRank p)).app K x)

theorem strictEvenRankUnaryGrade_map {K L : SimplexCategoryᵒᵖ}
    (f : K ⟶ L) (x : (strictEvenRankUnary p).obj K) :
    strictEvenRankUnaryGrade p L ((strictEvenRankUnary p).map f x) =
      strictEvenRankUnaryGrade p K x :=
  congrArg rankIndex (NatTrans.naturality_apply
    ((evalU (FinPt.of 1)).map (strictEvenRankHalfRank p)) f x)

/-- The simplicial subset at the prescribed half-rank. -/
def strictEvenRankUnaryFiber (i : ULift.{1} ℤ) : SSet.{1} where
  obj K := { x : (strictEvenRankUnary p).obj K // strictEvenRankUnaryGrade p K x = i }
  map f := TypeCat.ofHom fun x => Subtype.mk ((strictEvenRankUnary p).map f x.val)
    ((strictEvenRankUnaryGrade_map p f x.val).trans x.property)
  map_id K := by
    ext x
    exact ConcreteCategory.congr_hom ((strictEvenRankUnary p).map_id K) x.val
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom ((strictEvenRankUnary p).map_comp f g) x.val

def strictEvenRankUnaryFiberInclusion (i : ULift.{1} ℤ) :
    strictEvenRankUnaryFiber p i ⟶ strictEvenRankUnary p where
  app _ := ↾Subtype.val

private theorem fiberSigma_ext {K : SimplexCategoryᵒᵖ}
    {i j : ULift.{1} ℤ} (h : i = j) (x : (strictEvenRankUnaryFiber p i).obj K)
    (y : (strictEvenRankUnaryFiber p j).obj K) (hxy : x.val = y.val) :
    (⟨i, x⟩ : Σ i, (strictEvenRankUnaryFiber p i).obj K) = ⟨j, y⟩ := by
  subst h
  exact congrArg (Sigma.mk i) (Subtype.ext hxy)

/-- The unary space is the disjoint union of its simplicial half-rank fibres. -/
def strictEvenRankUnaryIso : sig (strictEvenRankUnaryFiber p) ≅ strictEvenRankUnary p where
  hom :=
    { app _ := ↾fun u => u.2.val
      naturality _ _ _ := rfl }
  inv :=
    { app K := ↾fun x => ⟨strictEvenRankUnaryGrade p K x, ⟨x, rfl⟩⟩
      naturality K L f := by
        ext x
        exact fiberSigma_ext p (strictEvenRankUnaryGrade_map p f x) _ _ rfl }
  hom_inv_id := by
    ext K x
    exact fiberSigma_ext p x.2.property _ _ rfl
  inv_hom_id := rfl

theorem strictEvenRankUnaryIso_incl (i : ULift.{1} ℤ) :
    sigι (strictEvenRankUnaryFiber p) i ≫ (strictEvenRankUnaryIso p).hom =
      strictEvenRankUnaryFiberInclusion p i := rfl

/-- The actual half-rank inclusions present the total unary integral homology
as the coproduct of the homology of the fibres. -/
def strictEvenRankUnaryHomology_isColimit (n : ℕ) :
    IsColimit (Cofan.mk ((strictEvenRankUnary p).homology liftedIntegerCoefficient n)
      (fun i => SSet.homologyMap (strictEvenRankUnaryFiberInclusion p i)
        liftedIntegerCoefficient n)) := by
  let hc := StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.isColimitCofanHomology
    (sigChainCofan (strictEvenRankUnaryFiber p)) (sigChainIsColimit _) n
  let H : SSet.{1} ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
    (SSet.chainComplexFunctor (ModuleCat.{1} (ULift.{1} ℤ))).obj liftedIntegerCoefficient ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n
  refine IsColimit.ofIsoColimit hc (Cofan.ext (H.mapIso (strictEvenRankUnaryIso p)) ?_)
  intro i
  exact (H.map_comp (sigι (strictEvenRankUnaryFiber p) i)
    (strictEvenRankUnaryIso p).hom).symm

def strictEvenRankUnaryHomologyIso (n : ℕ) :
    (∐ fun i => (strictEvenRankUnaryFiber p i).homology liftedIntegerCoefficient n) ≅
      (strictEvenRankUnary p).homology liftedIntegerCoefficient n :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso
    (strictEvenRankUnaryHomology_isColimit p n)

theorem strictEvenRankUnaryHomology_ι (n : ℕ) (i : ULift.{1} ℤ) :
    Sigma.ι _ i ≫ (strictEvenRankUnaryHomologyIso p n).hom =
      SSet.homologyMap (strictEvenRankUnaryFiberInclusion p i) liftedIntegerCoefficient n :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom
    (strictEvenRankUnaryHomology_isColimit p n) (Discrete.mk i)

end StableAdams.EvenPicardSpectrum.MayRectification

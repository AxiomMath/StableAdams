module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
public import TauCeti.Algebra.Category.ModuleCat.AB
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.ComponentRank

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
open StableAdams.McDuffSegalGroupCompletion StableAdams.McDuffSegalGroupCompletion.IntegralBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev liftedFiber (i : ULift.{1} ℕ) := originalMayUnaryFiber p i.down

private theorem fiberSigma_ext {K : SimplexCategoryᵒᵖ}
    {i j : ULift.{1} ℕ} (h : i = j) (x : (liftedFiber p i).obj K)
    (y : (liftedFiber p j).obj K) (hxy : x.val = y.val) :
    (⟨i, x⟩ : Σ i, (liftedFiber p i).obj K) = ⟨j, y⟩ := by
  subst h
  exact congrArg (Sigma.mk i) (Subtype.ext hxy)

/-- The unary May roof is the disjoint union of its actual natural-rank fibres. -/
def originalMayUnaryIso : sig (liftedFiber p) ≅ originalMayUnary p where
  hom :=
    { app _ := TypeCat.ofHom fun u => u.2.val
      naturality _ _ _ := rfl }
  inv :=
    { app K := TypeCat.ofHom fun x => ⟨ULift.up (originalMayUnaryGrade p K x), ⟨x, rfl⟩⟩
      naturality _ _ f := by
        ext x
        exact fiberSigma_ext p (congrArg ULift.up (originalMayUnaryGrade_map p f x)) _ _ rfl }
  hom_inv_id := by
    ext K x
    exact fiberSigma_ext p (ULift.ext x.2.property) _ _ rfl
  inv_hom_id := rfl

/-- The rank inclusions present the rectified source's unary integral
homology as a coproduct. -/
def originalMayUnaryHomology_isColimit (n : ℕ) :
    IsColimit (Cofan.mk ((originalMayUnary p).homology liftedIntegerCoefficient n)
      (fun k => SSet.homologyMap (originalMayUnaryFiberInclusion p k)
        liftedIntegerCoefficient n)) := by
  let hc := StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.isColimitCofanHomology
    (sigChainCofan (liftedFiber p)) (sigChainIsColimit _) n
  let H : SSet.{1} ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
    (SSet.chainComplexFunctor (ModuleCat.{1} (ULift.{1} ℤ))).obj liftedIntegerCoefficient ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n
  have lifted : IsColimit (Cofan.mk ((originalMayUnary p).homology liftedIntegerCoefficient n)
      (fun i : ULift.{1} ℕ => SSet.homologyMap (originalMayUnaryFiberInclusion p i.down)
        liftedIntegerCoefficient n)) := by
    refine IsColimit.ofIsoColimit hc (Cofan.ext (H.mapIso (originalMayUnaryIso p)) ?_)
    intro k
    exact (H.map_comp (sigι (liftedFiber p) k) (originalMayUnaryIso p).hom).symm
  exact (Cofan.isColimitEquivOfEquiv (Equiv.ulift : ULift.{1} ℕ ≃ ℕ).symm _) lifted

/-- On the rank-`k` summand the actual May leg maps to the half-rank-`k`
summand, via its checked map of simplicial fibres. -/
@[reassoc]
theorem originalMayStrictEvenUnaryHomology_square (n k : ℕ) :
    SSet.homologyMap (originalMayUnaryFiberInclusion p k) liftedIntegerCoefficient n ≫
      SSet.homologyMap (originalMayStrictEvenUnary p) liftedIntegerCoefficient n =
    SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient n ≫
      SSet.homologyMap (strictEvenRankUnaryFiberInclusion p (ULift.up (Int.ofNat k)))
        liftedIntegerCoefficient n := by
  let H : SSet.{1} ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
    (SSet.chainComplexFunctor (ModuleCat.{1} (ULift.{1} ℤ))).obj liftedIntegerCoefficient ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp, originalMayStrictEvenUnaryFiberMap_inclusion]

end StableAdams.EvenPicardSpectrum.MayRectification

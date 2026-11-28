module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.GammaCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem mapOfTotal_family {Z : SSet.{1}} (p : ℕ) [Fact p.Prime] (q : Z ⟶ CoCart.NFin.{1})
    (F : Over.mk q ⟶ Over.mk (picardCoreProjection p)) (m : ℕ) :
    gammaFibreInclude q m ≫ PtSSet.toSSet.map ((mapOfTotal p q F).hom.app (FinPt.of m)) =
      CommaRect.fibMap q (CoCart.pt m) F.left (Over.w F) ≫ gammaFibreInclude (picardCoreProjection p) m := by
  unfold gammaFibreInclude
  rw [Category.assoc]
  refine (congrArg (CommaRect.incl q (CoCart.pt m) ≫ ·) (mapOfTotal_quotient p q F (FinPt.of m))).trans ?_
  change _ ≫ CommaRect.LBf F.left (Over.w F) (CoCart.pt m) ≫ _ = _
  let v := (GammaNormalize.quotientMap (PicardGamma.diagram (picardCoreProjection p))).app (FinPt.of m)
  exact (Category.assoc (CommaRect.incl q (CoCart.pt m)) (CommaRect.LBf F.left (Over.w F) (CoCart.pt m)) v).symm.trans
    ((congrArg (· ≫ v) (CommaRect.incl_LBf q (CoCart.pt m) F.left (Over.w F))).trans (Category.assoc _ _ _))

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev q := mayOperatorBarFirstProjection (X p)
variable (h : MayOperatorBarGrothLaws (X p))
private abbrev R := sphereMayOperatorBarPicardOver p h

/-- The actual retained family over an arity, in every simplicial degree. -/
def originalMayRightFibreFamily (m : ℕ) :
    (CommaRect.Eb (q p) (CoCart.pt m)).toSSet ⟶
      (CommaRect.Eb (picardCoreProjection p) (CoCart.pt m)).toSSet :=
  CommaRect.fibMap (q p) (CoCart.pt m) (R p h).left (Over.w _)

/-- The normalized right leg on the entire fibre agrees with the retained family. -/
theorem originalMayRightLeg_fibreFamily (m : ℕ) :
    gammaFibreInclude (q p) m ≫ PtSSet.toSSet.map ((sphereMayOperatorBarToPicard p h).hom.app (FinPt.of m)) =
      originalMayRightFibreFamily p h m ≫ gammaFibreInclude (picardCoreProjection p) m :=
  mapOfTotal_family p (q p) (R p h) m

theorem originalMayRightLeg_fibreFamily_ambient (m : ℕ) :
    originalMayRightFibreFamily p h m ≫ (CommaRect.Eb (picardCoreProjection p) (CoCart.pt m)).ι ≫
        InvertiblePresentation.inclusion (presentation p) (monoidalPresentation p) =
      (CommaRect.Eb (q p) (CoCart.pt m)).ι ≫ (mayOperatorBarSpectrumOverBase (X p) p h).left := by
  exact (Category.assoc _ _ _).symm.trans
    ((Category.assoc (CommaRect.Eb (q p) (CoCart.pt m)).ι (R p h).left _).trans
      (congrArg ((CommaRect.Eb (q p) (CoCart.pt m)).ι ≫ ·) (sphereMayOperatorBarPicardOver_inclusion p h)))

end StableAdams.EvenPicardSpectrum.MayRectification

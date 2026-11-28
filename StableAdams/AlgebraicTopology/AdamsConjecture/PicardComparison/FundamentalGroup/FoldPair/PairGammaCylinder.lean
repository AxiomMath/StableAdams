module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairPicardCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.GammaCylinder
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev K₂ (p : ℕ) (D U V : CofSp) := nativePairCore p D U V
private abbrev projP (p : ℕ) := qP (Pp p) (hmP p)

section

variable (p : ℕ) (D U V : CofSp)
  (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (f : FinPt.of 2 ⟶ FinPt.of 1)

private abbrev pairH :=
  nativePairPicardCylinder p D U V evU evV (InvertibleComponents.baseMap f)

private abbrev pairH_over :=
  nativePairPicardCylinder_over p D U V evU evV (InvertibleComponents.baseMap f)

def nativePairGammaCyl :=
  gammaCylinder (projP p) f (pairH p D U V evU evV f) (pairH_over p D U V evU evV f)

def nativePairGammaSrc := gammaCylinder_source (projP p) (FinPt.fold 2)
  (pairH p D U V evU evV (FinPt.fold 2)) (pairH_over p D U V evU evV (FinPt.fold 2))

def nativePairGammaTgt := gammaCylinder_target (projP p) f
  (pairH p D U V evU evV f) (pairH_over p D U V evU evV f)

theorem nativePairGammaTgt_read :
    nativePairGammaTgt p D U V evU evV f ≫ (CommaRect.Eb (projP p) (CoCart.pt 1)).ι ≫
      InvertiblePresentation.inclusion (Pp p) (hmP p) =
      nativePairCoreInclusion p D U V ≫ (specY (WJp p)).map (InvertibleComponents.baseMap f) ≫
        fiberIncl (specY (WJp p)) (CoCart.pt 1) := by
  rw [nativePairGammaTgt, gammaCylinder_target, ← Category.assoc, ContrFiber.fibLift_ι, Category.assoc]
  exact nativePairPicardCylinder_target_read p D U V evU evV (InvertibleComponents.baseMap f)

theorem nativePairGammaCyl_zero :
    CoCart.vI (K₂ p D U V) 0 ≫ nativePairGammaCyl p D U V evU evV f =
      nativePairGammaSrc p D U V evU evV ≫ gammaFibreInclude (projP p) 2 ≫
        PtSSet.toSSet.map ((PicardGamma.gamma (projP p)).obj.map f) := by
  apply gammaCylinder_zero
  refine (nativePairPicardCylinder_source_independent p D U V evU evV
    (InvertibleComponents.baseMap f) (InvertibleComponents.baseMap (FinPt.fold 2))).trans ?_
  exact (ContrFiber.fibLift_ι (projP p) (CommaRect.bv (CoCart.pt 2))
    (CoCart.vI (K₂ p D U V) 0 ≫ pairH p D U V evU evV (FinPt.fold 2))
    ((Category.assoc _ _ _).trans
      (gammaCylinder_zero_over (projP p) (FinPt.fold 2) (pairH p D U V evU evV (FinPt.fold 2))
        (pairH_over p D U V evU evV (FinPt.fold 2))))).symm

theorem nativePairGammaCyl_one :
    CoCart.vI (K₂ p D U V) 1 ≫ nativePairGammaCyl p D U V evU evV f =
      nativePairGammaTgt p D U V evU evV f ≫ gammaFibreInclude (projP p) 1 := by
  apply gammaCylinder_one
  exact (ContrFiber.fibLift_ι (projP p) (CommaRect.bv (CoCart.pt 1))
    (CoCart.vI (K₂ p D U V) 1 ≫ pairH p D U V evU evV f)
    ((Category.assoc _ _ _).trans
      (gammaCylinder_one_over (projP p) f (pairH p D U V evU evV f)
        (pairH_over p D U V evU evV f)))).symm

end

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

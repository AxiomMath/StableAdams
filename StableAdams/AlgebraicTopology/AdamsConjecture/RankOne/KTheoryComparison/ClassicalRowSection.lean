module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.FractureZigzagInvariance
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.FractureZigzagInvariance

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EtaleHomotopyType StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SectionedFibrationClassification.CBar
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
open private derivedZeroIso from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
open private classicalGL from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.FractureZigzagInvariance

def placGradeSegalEntrance (G : GradedGamma.{1}) (J : Vec 1) :=
  toHo.map (fv G 1 J) ≫ placSegalZeroUnit G.E

private def arrowIso {G H : GradedGamma.{1}} (g : GradedHom G H)
    (hg : GammaSpace.IsLevelWeakEquivalence g.f.hom) (J : Vec 1) :=
  Localization.isoOfHom toHo SSetW.weakEquivalences (g.fiberMap 1 J)
    (fiberMap_weq g 1 J (hg (FinPt.of 1)))

private theorem square {G H : GradedGamma.{1}} (g : GradedHom G H)
    (hg : GammaSpace.IsLevelWeakEquivalence g.f.hom) (J : Vec 1) :
    (arrowIso g hg J).hom ≫ placGradeSegalEntrance H J =
      placGradeSegalEntrance G J ≫ derivedZeroSpace.map (derivedZeroIso g hg).hom := by
  change toHo.map (g.fiberMap 1 J) ≫ toHo.map (fv H 1 J) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp,fiberMap_fv,Functor.map_comp,Category.assoc,
    placSegalZeroUnit_natural,← Category.assoc]
  rfl

private theorem invSquare {A B C D : SSetW.weakEquivalences.{1}.Localization} (u : A ≅ B) (v : C ≅ D)
    (a : A ⟶ C) (b : B ⟶ D) (h : u.hom ≫ b = a ≫ v.hom) :
    u.inv ≫ a = b ≫ v.inv := by
  apply (Iso.inv_comp_eq u).2
  rw [← Category.assoc,h,Category.assoc,Iso.hom_inv_id,Category.comp_id]

private theorem transSquare {A B C D E F : SSetW.weakEquivalences.{1}.Localization}
    {a : A ⟶ D} {b : B ⟶ E} {c : C ⟶ F} {u : A ⟶ B} {v : B ⟶ C}
    {s : D ⟶ E} {t : E ⟶ F} (h : u ≫ b = a ≫ s) (k : v ≫ c = b ≫ t) :
    (u ≫ v) ≫ c = a ≫ s ≫ t := by rw [Category.assoc,k,← Category.assoc,h,Category.assoc]

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
def placBLocUnary_toClassicalGrade :
    toHo.obj ((liftedBLocGraded p).fiber 1 J) ≅ toHo.obj (((classicalGL p).X.sec 1 J).obj (zeroRS 1)) :=
  (arrowIso (liftedBLocToZero p) (liftedBLocToZero_levelWeak p) J) ≪≫
    (arrowIso (localizedZTWeakBGLNatZero p) (localizedZTWeakBGLNatZero_levelWeak p) J).symm ≪≫
    (arrowIso (localizedZTWeakRowZero p analyticBaseVertex) (localizedZTWeakRowZero_levelWeak p analyticBaseVertex) J) ≪≫
    (toHo.mapIso (zSecIso (classicalGL p) 1 J)).symm

theorem placBLocUnary_toClassicalGrade_entrance :
    (placBLocUnary_toClassicalGrade p J).hom ≫ placClassicalUnary_toLocalBU p J =
      placGradeSegalEntrance (liftedBLocGraded p) J ≫ derivedZeroSpace.map (derivedRowZeroToBLoc p analyticBaseVertex).inv ≫
        derivedZeroSpace.map (localizedRowRankPullbackIso p analyticBaseVertex).hom ≫ (kuZeroSpaceIso p).hom := by
  let a := square (liftedBLocToZero p) (liftedBLocToZero_levelWeak p) J
  let b := square (localizedZTWeakBGLNatZero p) (localizedZTWeakBGLNatZero_levelWeak p) J
  let c := square (localizedZTWeakRowZero p analyticBaseVertex) (localizedZTWeakRowZero_levelWeak p analyticBaseVertex) J
  have bi := invSquare _ (derivedZeroSpace.mapIso _) _ _ b
  have h := transSquare a (transSquare bi c)
  simp only [placBLocUnary_toClassicalGrade,placClassicalUnary_toLocalBU,zeroCoefficientTargetInclusion,
    Functor.map_comp,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
    Iso.inv_hom_id_assoc]
  let z := zSecIso (classicalGL p) 1 J
  have hz : (toHo.mapIso z).inv ≫ toHo.map z.hom = 𝟙 _ := (toHo.mapIso z).inv_hom_id
  rw [← Category.assoc (toHo.mapIso z).inv (toHo.map z.hom),hz,Category.id_comp]
  have H := congrArg (· ≫ derivedZeroSpace.map (localizedRowRankPullbackIso p analyticBaseVertex).hom ≫ (kuZeroSpaceIso p).hom) h
  simp only [derivedRowZeroToBLoc,Iso.trans_inv,Iso.symm_inv,Functor.map_comp,
    Functor.mapIso_inv,placGradeSegalEntrance,Category.assoc] at H ⊢
  exact H

end StableAdams.PLocalStableAdamsConjecture

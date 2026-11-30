module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture
private abbrev gradeAt (A : RigSObj.{1}) (J : Vec 1) := ((RF.obj A).X.sec 1 J).obj (zeroRS 1)

def placUnaryRFGradeEntrance (A : RigSObj.{1}) (J : Vec 1) :=
  toHo.map (zeroCoefficientTargetInclusion (RF.obj A) 1 J) ≫ placSegalZeroUnit (reedyZeroSection A)

private theorem gradeEntrance_naturality {A B : RigSObj.{1}} (g : A ⟶ B) (J : Vec 1) :
    toHo.map ((RF.map g).φ 1 J (zeroRS 1)) ≫ placUnaryRFGradeEntrance B J =
      placUnaryRFGradeEntrance A J ≫ derivedZeroSpace.map (Ho.map (GammaSpace.nablaMap (rfZeroMap g))) := by
  unfold placUnaryRFGradeEntrance
  rw [← Category.assoc,← Functor.map_comp,zeroCoefficientTargetInclusion_rigHom,Functor.map_comp,Category.assoc]
  change _ ≫ (toHo.map (PtSSet.toSSet.map ((rfZeroMap g).hom.app (FinPt.of 1))) ≫ _) = _
  rw [placSegalZeroUnit_natural, ← Category.assoc]

theorem IsZeroSectionZigzag.exists_unaryEntranceIso {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e) (J : Vec 1) :
    ∃ u : toHo.obj (gradeAt A J) ≅ toHo.obj (gradeAt B J),
      u.hom ≫ placUnaryRFGradeEntrance B J = placUnaryRFGradeEntrance A J ≫ derivedZeroSpace.map e.hom := by
  induction h with
  | rel g hg =>
    let f := (RF.map g).φ 1 J (zeroRS 1)
    let u := Localization.isoOfHom toHo SSetW.weakEquivalences f ((isEquiv_RF_map hg) 1 J (zeroRS 1))
    exact ⟨u,gradeEntrance_naturality g J⟩
  | refl => exact ⟨Iso.refl _,by simp⟩
  | symm h ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u.symm,(Iso.inv_comp_eq u).2 ?_⟩
    rw [← Category.assoc,hu,Category.assoc,← Functor.map_comp]
    simp
  | trans h h' ih ih' =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ih'
    refine ⟨u ≪≫ v,?_⟩
    simp only [Iso.trans_hom,Functor.map_comp,Category.assoc,hv,← Category.assoc u.hom,hu]

open private markedFracture from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
private abbrev classicalGL (p : ℕ) [Fact p.Prime] := PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
def placClassicalUnary_toLocalBU (J : Vec 1) :=
  toHo.map (zeroCoefficientTargetInclusion (classicalGL p) 1 J) ≫
    placSegalZeroUnit (classicalGL p).X.zeroGamma ≫
    derivedZeroSpace.map (localizedRowRankPullbackIso p analyticBaseVertex).hom ≫ (kuZeroSpaceIso p).hom

theorem placClassicalUnary_markedLine_toLocalBU (e : sourceComparison p q)
    (he : IsZeroSectionZigzag _ _ e) (J : Vec 1) :
    ∃ u : toHo.obj (((classicalGL p).X.sec 1 J).obj (zeroRS 1)) ≅ toHo.obj (gradeAt (markedFracture p q) J),
      u.hom ≫ placMarkedUnary_toLocalBU p q e J = placClassicalUnary_toLocalBU p J := by
  obtain ⟨v,hv⟩ := he.exists_unaryEntranceIso J
  let η := ηR.app (classicalGL p)
  let w := Localization.isoOfHom toHo SSetW.weakEquivalences (η.φ 1 J (zeroRS 1))
    (isEquiv_ηR _ 1 J (zeroRS 1))
  have hη : w.hom ≫ placUnaryRFGradeEntrance (classicalGL p) J =
      toHo.map (zeroCoefficientTargetInclusion (classicalGL p) 1 J) ≫
        placSegalZeroUnit (classicalGL p).X.zeroGamma ≫ derivedZeroSpace.map (classicalRowUnitIso p).hom := by
    change toHo.map (η.φ 1 J (zeroRS 1)) ≫ (toHo.map _ ≫ _) = _
    rw [← Category.assoc,← Functor.map_comp,zeroCoefficientTargetInclusion_rigHom,Functor.map_comp,Category.assoc]
    rw [placSegalZeroUnit_natural]
    rfl
  have hv' : v.inv ≫ (placUnaryRFGradeEntrance (markedFracture p q) J ≫ derivedZeroSpace.map e.hom) =
      placUnaryRFGradeEntrance (classicalGL p) J :=
    (Iso.inv_comp_eq v).2 hv.symm
  refine ⟨w ≪≫ v.symm,?_⟩
  change (w.hom ≫ v.inv) ≫ placUnaryRFGradeEntrance _ J ≫ derivedZeroSpace.map (fractureToKuIsoOfRow p q e).hom ≫ _ = _
  simp only [fractureToKuIsoOfRow,kuIsoLocalizedBGL,Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Iso.symm_inv,Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (placUnaryRFGradeEntrance _ J),← Category.assoc v.inv,hv',
    ← Category.assoc w.hom,hη]
  simp only [placClassicalUnary_toLocalBU,Category.assoc,← Functor.map_comp_assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Functor.map_id,
    Category.id_comp]

end StableAdams.PLocalStableAdamsConjecture

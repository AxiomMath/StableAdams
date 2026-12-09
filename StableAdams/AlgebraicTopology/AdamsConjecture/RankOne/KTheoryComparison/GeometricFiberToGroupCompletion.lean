module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.ClassicalRowSection
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.GroupCompletionSquare
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EtaleHomotopyType StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SectionedFibrationClassification.CBar
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private kToB kToB_weak kToVirtual KLifted L from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
open private markedFracture from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private arrowIso square from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.ClassicalRowSection
open private derivedZeroIso from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
open private nS s b from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.GroupCompletionSquare
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private theorem liftVirtual_unit :
    placSegalZeroUnit (gammaUL (sLocV (L p))) ≫ derivedZeroSpace.map (Ho.map (nS p).inv) =
      kuRankLocalVirtualUnaryUnit p := by
  rw [derivedZeroSpace_map]
  simp only [placSegalZeroUnit,Category.assoc,Iso.app_inv,Iso.inv_hom_id_app_assoc]
  rfl

theorem placGeometricUnary_markedLine_toVirtual (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e) (J : Vec 1) :
    ∃ u : toHo.obj ((KLifted p).fiber 1 J) ≅
        toHo.obj (((RF.obj (markedFracture p q)).X.sec 1 J).obj (zeroRS 1)),
      u.hom ≫ placMarkedUnary_toLocalBU p q e J =
        toHo.map (fv (KLifted p) 1 J ≫ PtSSet.toSSet.map ((kToVirtual p).hom.app (FinPt.of 1))) ≫
          kuRankLocalVirtualUnaryUnit p ≫ (kuRankLocalVirtualZeroIso p).hom := by
  let g := ghUL (kToB p)
  let w := arrowIso g (kToB_weak p) J
  obtain ⟨v,hv⟩ := placClassicalUnary_markedLine_toLocalBU p q e he J
  refine ⟨w ≪≫ placBLocUnary_toClassicalGrade p J ≪≫ v,?_⟩
  simp only [Iso.trans_hom,Category.assoc,hv,placBLocUnary_toClassicalGrade_entrance]
  rw [← Category.assoc w.hom, square]
  have stable : Ho.map (b p) ≫ (derivedRowZeroToBLoc p analyticBaseVertex).inv ≫ (localizedRowRankPullbackIso p analyticBaseVertex).hom ≫
      (kuRankLocalVirtualIso p).hom = Ho.map (s p) ≫ Ho.map (nS p).inv := by
    apply (cancel_mono (Ho.map (nS p).hom)).1
    simp only [Category.assoc,← Ho.map_comp (nS p).inv,Iso.inv_hom_id,Ho.map_id,Category.comp_id]
    exact placGeometricGrade_virtualSquare p
  change (placGradeSegalEntrance _ J ≫ derivedZeroSpace.map (Ho.map (b p))) ≫ _ = _
  simp only [kuZeroSpaceIso,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
  rw [← Functor.map_comp_assoc,← Functor.map_comp_assoc,← Functor.map_comp_assoc]
  rw [Category.assoc,Category.assoc,stable,Functor.map_comp]
  simp only [placGradeSegalEntrance,Category.assoc,Functor.map_comp]
  rw [← liftVirtual_unit p]
  have nat := placSegalZeroUnit_natural (kToVirtual p)
  apply congrArg (toHo.map (fv (KLifted p) 1 J) ≫ ·)
  have hnat := congrArg (· ≫ derivedZeroSpace.map (Ho.map (nS p).inv) ≫ (kuRankLocalVirtualZeroIso p).hom) nat.symm
  simp only [Category.assoc] at hnat ⊢
  exact hnat

end StableAdams.PLocalStableAdamsConjecture

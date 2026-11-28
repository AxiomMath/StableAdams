module

import all StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.MovingFrameEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
import StableAdams.Topology.Category.CGWH.OrbitQuotient

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

open private Frames frameObjects in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame
open private rfMayClassifierUnpointed from StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance

private theorem discSing_map_eq {A : Type 1} [TopologicalSpace A]
    (compactlyGenerated : UCompactlyGeneratedSpace.{1} A)
    {target : KArrowCat.{1}} (classify : KArrowFunctor (KBar.discCat A compactlyGenerated) target)
    (constant : ∀ left right, classify.obMap left = classify.obMap right)
    (degree : SimplexCategoryᵒᵖ)
    (left right : (KBar.discCat A compactlyGenerated).singNerve.obj degree) :
    classify.singNerveMap.app degree left = classify.singNerveMap.app degree right := by
  rw [classify.singNerveMap_app, classify.singNerveMap_app]
  apply (TopCat.toSSetObjEquiv (target.internalNerve.obj degree) degree).injective
  change (classify.nerveMap.app degree).hom.comp (TopCat.toSSetObjEquiv _ degree left) =
    (classify.nerveMap.app degree).hom.comp (TopCat.toSSetObjEquiv _ degree right)
  ext point
  let disc := KBar.discCat A compactlyGenerated
  let length := degree.unop.len
  let chart := KBar.discCat.levelHomeo compactlyGenerated length
  let leftString : disc.Level length := TopCat.toSSetObjEquiv (disc.internalNerve.obj degree) degree left point
  let rightString : disc.Level length := TopCat.toSSetObjEquiv (disc.internalNerve.obj degree) degree right point
  change classify.levelMap length leftString = classify.levelMap length rightString
  rw [← chart.symm_apply_apply leftString, ← chart.symm_apply_apply rightString]
  change classify.levelMap length (disc.constString (chart leftString) length) =
    classify.levelMap length (disc.constString (chart rightString) length)
  exact (classify.levelMap_constString (chart leftString) length).trans
    ((congrArg (fun point => target.constString point length)
      (constant (chart leftString) (chart rightString))).trans
      (classify.levelMap_constString (chart rightString) length).symm)

set_option maxHeartbeats 300000 in
theorem rfMayClassifier_moving_frame_constant
    (base : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (sectioned : IsSectioned X (RF.obj base))
    (grade : Vec 1) (degree : SimplexCategoryᵒᵖ)
    (left right : (TopCat.toSSet.obj (TopCat.of (Frames base X grade))).obj degree) :
    let classifier := PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier base X sectioned).hom.app (FinPt.of 1))
    let moving := (rankOneF3_moving_frame base X grade).app degree
    classifier.app degree ⟨grade, moving left⟩ = classifier.app degree ⟨grade, moving right⟩ := by
  let may := zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade
  let classify := zeroMayClassifierEnr (RF.obj base) X grade
  let forget := (frameObjects base X grade).comp classify
  have underlying :
      PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier base X sectioned).hom.app (FinPt.of 1)) =
        (rfMayClassifierUnpointed base X sectioned).app (FinPt.of 1) :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toSSet_map_liftHom _ _
  dsimp only
  rw [underlying]
  change may.app degree ((zeroMayClassifierGrade (RF.obj base) X grade).app degree
      ((rankOneF3_moving_frame base X grade).app degree left)) =
    may.app degree ((zeroMayClassifierGrade (RF.obj base) X grade).app degree
      ((rankOneF3_moving_frame base X grade).app degree right))
  unfold rankOneF3_moving_frame zeroMayClassifierGrade
  simp only [NatTrans.comp_app_apply]
  have classEq := discSing_map_eq _ forget (fun _ _ => rfl) degree
    ((KBar.discCat.singIso _).inv.app degree left) ((KBar.discCat.singIso _).inv.app degree right)
  dsimp only [forget] at classEq
  rw [KArrowFunctor.singNerveMap_comp] at classEq
  exact congrArg (fun simplex => may.app degree (((rigHomW (selfEqFixedSmash X)).φ 1 grade
    (zeroRS 1)).app degree simplex)) classEq

end StableAdams.SectionedFibrationClassification.CBar

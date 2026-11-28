module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
import all StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.RankOneFiberDegree StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

open private rfMayClassifierUnpointed from StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
open private zeroCoefficientTargetInclusion_val from
  StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation

private theorem zeroMayClassifierGrade_eq_frameJ
    (base : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (grade : Vec 1) :
    zeroMayClassifierGrade (RF.obj base) X grade = frameJ base X grade (zeroRS 1) := by
  rw [zeroMayClassifierGrade, zeroMayClassifierEnr, KArrowFunctor.singNerveMap_comp,
    frameJ, frameJpm]
  rfl

set_option maxHeartbeats 160000 in
theorem rfMayClassifier_correctedFrame_edge
    (base : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (sectioned : IsSectioned X (RF.obj base))
    (grade : Vec 1) (label : GK (rankOneFactors X grade))
    (frame : PE (rankOneFactors X grade) (replacementDiagram base grade ⋙ SSet.toTop))
    (edge : (frameJ base X grade (zeroRS 1)).app (op ⦋1⦌)
      (correctedFrameSimplex base X grade label frame) = forwardFrameSimplex X grade label) :
    (PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier base X sectioned).hom.app (FinPt.of 1))).app
      (op ⦋1⦌) ⟨grade, correctedFrameSimplex base X grade label frame⟩ =
      mayF4OriginalZeroSimplex X grade label := by
  have underlying :
      PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier base X sectioned).hom.app (FinPt.of 1)) =
        (rfMayClassifierUnpointed base X sectioned).app (FinPt.of 1) :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toSSet_map_liftHom _ _
  rw [underlying]
  change (zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade).app
    (op ⦋1⦌) ((zeroMayClassifierGrade (RF.obj base) X grade).app (op ⦋1⦌)
      (correctedFrameSimplex base X grade label frame)) = _
  rw [zeroMayClassifierGrade_eq_frameJ, edge]
  apply Subtype.ext
  exact zeroCoefficientTargetInclusion_val (mayRigSObjK (selfEqFixedSmash X)) 1 grade
    (op ⦋1⦌) (forwardFrameSimplex X grade label)

end StableAdams.SectionedFibrationClassification.CBar

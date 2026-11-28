module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.MovingFrameEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.ClassifierFrameEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.DegenerateLegs
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.ClassifierMovingFrame

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.RankOneFiberDegree StableAdams.EvenPicardSpectrum.MayRectification
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private Frames in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame
open private B in StableAdams.RankOneFiberDegree.frame_relative_forward
open private transportIn correctionIn edgeIn movingLeg in descend_frame_path_edge
open private markedPoint directedPath intervalChart transportEdge correctionEdge from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath

variable (base : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (sectioned : IsSectioned X (RF.obj base))
  (grade : Vec 1)

def rfZeroRigidBarGradeInclusion :
    (B base X grade).singNerve ⟶
      PtSSet.toSSet.obj ((rfZeroRigidBarGamma base X sectioned).obj.obj (FinPt.of 1)) where
  app _ := TypeCat.ofHom fun simplex => ⟨grade, simplex⟩
  naturality _ _ _ := rfl

local notation "classifier" =>
  PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier base X sectioned).hom.app (FinPt.of 1))

local notation "mayZero" =>
  PtSSet.toSSet.obj ((mayRigSObjK (selfEqFixedSmash X)).X.zeroGamma.obj.obj (FinPt.of 1))

private theorem degenerate_of_constant {source target : SSet.{1}} (leg : source ⟶ target)
    (sample : source _⦋1⦌)
    (constant : ∀ other : source _⦋1⦌, leg.app (op ⦋1⦌) sample = leg.app (op ⦋1⦌) other) :
    ∃ vertex0 : target _⦋0⦌, leg.app (op ⦋1⦌) sample = target.σ 0 vertex0 := by
  let initial := source.δ 1 sample
  refine ⟨leg.app (op ⦋0⦌) initial, (constant (source.σ 0 initial)).trans ?_⟩
  exact NatTrans.naturality_apply leg (SimplexCategory.σ 0).op initial

set_option maxHeartbeats 300000 in
theorem rfMayClassifier_movingLeg_degenerate
    (sample : (TopCat.toSSet.obj (TopCat.of (Frames base X grade))) _⦋1⦌) :
    let leg := rankOneF3_moving_frame base X grade ≫
      rfZeroRigidBarGradeInclusion base X sectioned grade ≫ classifier
    ∃ vertex0 : mayZero _⦋0⦌, leg.app (op ⦋1⦌) sample = (mayZero).σ 0 vertex0 := by
  exact degenerate_of_constant (rankOneF3_moving_frame base X grade ≫
    rfZeroRigidBarGradeInclusion base X sectioned grade ≫ classifier) sample
    (rfMayClassifier_moving_frame_constant base X sectioned grade (op ⦋1⦌) sample)

set_option maxHeartbeats 350000 in
theorem rfMayClassifier_gluedReturn_terminal
    (diagram : pathEdgeShape ⟶ (B base X grade).singNerve)
    (transport correction : C(ULift.{1} I, Frames base X grade))
    (transportEq : transportIn ≫ diagram = movingLeg base X grade transport)
    (correctionEq : correctionIn ≫ diagram = movingLeg base X grade correction)
    (label : GK (rankOneFactors X grade)) (frame : Frames base X grade)
    (edgeEq : edgeIn ≫ diagram = SSet.yonedaEquiv.symm (correctedFrameSimplex base X grade label frame))
    (frameEq : (frameJ base X grade (zeroRS 1)).app (op ⦋1⦌)
      (correctedFrameSimplex base X grade label frame) = forwardFrameSimplex X grade label) :
    let classified := diagram ≫ rfZeroRigidBarGradeInclusion base X sectioned grade ≫ classifier
    SSet.yonedaEquiv (edgeIn ≫ classified) = mayF4OriginalZeroSimplex X grade label ∧
    ∃ start : markedPoint ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ classified) =
        markedPoint (SSet.stdSimplex.δ 1 ≫ (edgeIn ≫ classified)),
      ∃ finish : markedPoint ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ classified) =
          markedPoint (SSet.stdSimplex.δ 0 ≫ (edgeIn ≫ classified)),
        (f4_realized_return classified).Homotopic ((directedPath (edgeIn ≫ classified)).cast start finish) := by
  dsimp only
  let includeGrade := rfZeroRigidBarGradeInclusion base X sectioned grade
  let classified := diagram ≫ includeGrade ≫ classifier
  have terminal : SSet.yonedaEquiv (edgeIn ≫ classified) = mayF4OriginalZeroSimplex X grade label := by
    dsimp only [classified]
    rw [← Category.assoc, edgeEq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact rfMayClassifier_correctedFrame_edge base X sectioned grade label frame frameEq
  have chartDegenerate (piece : _ ⟶ pathEdgeShape) (travel : C(ULift.{1} I, Frames base X grade))
      (pieceEq : piece ≫ diagram = movingLeg base X grade travel) :
      ∃ vertex0 : mayZero _⦋0⦌, SSet.yonedaEquiv ((intervalChart ≫ piece) ≫ classified) =
        (mayZero).σ 0 vertex0 := by
    dsimp only [classified, movingLeg] at pieceEq ⊢
    rw [Category.assoc intervalChart piece, ← Category.assoc piece diagram, pieceEq]
    simp only [Category.assoc, SSet.yonedaEquiv_comp]
    exact rfMayClassifier_movingLeg_degenerate base X sectioned grade _
  obtain ⟨start, startDegenerate⟩ := chartDegenerate transportIn transport transportEq
  obtain ⟨middle, middleDegenerate⟩ := chartDegenerate correctionIn correction correctionEq
  exact ⟨terminal, f4_realized_return_homotopic_terminal classified start middle startDegenerate middleDegenerate⟩

end StableAdams.RankOneFiberDegree.CoconeGluing

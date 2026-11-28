module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.AdamsOperation
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open scoped unitInterval

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private Frames in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame
open private B in StableAdams.RankOneFiberDegree.frame_relative_forward
open private transportIn correctionIn edgeIn markIn movingLeg from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone

theorem descend_markedFrame_correction_path (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1})
    (J : Vec 1) (frame : Frames A X J) (g : GK (rankOneFactors X J))
    (track : C(I, Frames A X J)) (correction : Path (track 1) (actP g frame)) :
    let clock : C(ULift.{1} I, I) := ⟨ULift.down, continuous_uliftDown⟩
    ∃ diagram : pathEdgeShape ⟶ (B A X J).singNerve,
      transportIn ≫ diagram = movingLeg A X J (track.comp clock) ∧
      correctionIn ≫ diagram = movingLeg A X J (correction.toContinuousMap.comp clock) ∧
      edgeIn ≫ diagram = SSet.yonedaEquiv.symm (correctedFrameSimplex A X J g frame) ∧
      markIn ≫ diagram = SSet.yonedaEquiv.symm (rfMarkedFrame A X J frame) := by
  intro clock
  obtain ⟨diagram, ht, hc, he, hm⟩ := descend_frame_path_edge A X J frame g track
    correction.symm.toContinuousMap clock clock rfl rfl rfl
    correction.symm.target.symm correction.symm.source
  refine ⟨diagram, ht, hc.trans ?_, he, hm⟩
  apply congrArg (movingLeg A X J)
  ext t
  exact congrArg correction (unitInterval.symm_symm _)

end StableAdams.RankOneFiberDegree.CoconeGluing

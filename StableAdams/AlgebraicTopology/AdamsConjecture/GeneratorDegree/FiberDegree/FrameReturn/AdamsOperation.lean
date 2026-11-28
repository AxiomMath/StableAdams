module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Classifier
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Postcomposition

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedSmashFibration.Fibrewise
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.PrincipalizationPushforward
open StableAdams.RankOneFiberDegree
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private Frames in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame
open private B c in StableAdams.RankOneFiberDegree.frame_relative_forward
open private endpoint transportIn edgeIn movingLeg markIn moving_endpoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
open private transportEdge intervalChart chart_start from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath

variable (base : RigSObj.{1}) (adams : base ⟶ base) (X : SmashPow.PtSSet.{1})
  (sectioned : IsSectioned X (RF.obj base)) (adamsEquiv : RigSObj.IsEquiv (RF.map adams)) (grade : Vec 1)

local notation "row" => rfZeroRigidBarGamma base X sectioned
local notation "action" => rfZeroRigidBarGammaAdams base adams X sectioned adamsEquiv
local notation "sectionedRow" => (⟨RF.obj base, sectioned⟩ : Sectioned X)
local notation "sectionedAction" =>
  StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence (A := sectionedRow) (B := sectionedRow)
    (RF.map adams) adamsEquiv

def rfMarkedFrame (frame : Frames base X grade) : (B base X grade).singNerve _⦋0⦌ :=
  (B base X grade).singBase (c X grade, frame) (op ⦋0⦌)

set_option maxHeartbeats 300000 in
theorem rfMarkedFrame_adams_app (frame : Frames base X grade) :
    let incl := rfZeroRigidBarGradeInclusion base X sectioned grade
    let unaryAction := PtSSet.toSSet.map ((action).hom.app (FinPt.of 1))
    unaryAction.app (op ⦋0⦌) (incl.app (op ⦋0⦌) (rfMarkedFrame base X grade frame)) =
      incl.app (op ⦋0⦌) (rfMarkedFrame base X grade (postPE sectionedAction 1 grade frame)) := by
  let incl := rfZeroRigidBarGradeInclusion base X sectioned grade
  have underlying : PtSSet.toSSet.map ((action).hom.app (FinPt.of 1)) =
      (zeroRigidBarDiagramAdams sectionedRow sectionedAction).app (FinPt.of 1) :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toSSet_map_liftHom _ _
  dsimp only
  rw [underlying]
  change incl.app (op ⦋0⦌) ((rigPost sectionedAction grade (zeroRS 1)).functor.singNerveMap.app
    (op ⦋0⦌) (rfMarkedFrame base X grade frame)) = _
  exact congrArg (incl.app (op ⦋0⦌))
    ((rigPost sectionedAction grade (zeroRS 1)).functor.singNerveMap_base (c X grade, frame) (op ⦋0⦌))

theorem rfMarkedFrame_postPE_eq_postP
    (rigid : RigidHyp (rankOneFactors X grade) ((RF.obj base).X.sec 1 grade ⋙ SSet.toTop))
    (weak : ∀ slot point, IsCubicalWeakEquivalence
      (fibφ (realSections (RF.map adams) 1 grade) slot point))
    (frame : Frames base X grade) :
    postPE sectionedAction 1 grade frame =
      postP (realSections (RF.map adams) 1 grade) rigid weak frame := by
  apply PtoNE_injective
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem f4_actual_twisted_return
    (diagram : pathEdgeShape ⟶ (B base X grade).singNerve)
    (track : C(I, Frames base X grade)) (frame : Frames base X grade)
    (transportEq : transportIn ≫ diagram =
      movingLeg base X grade (track.comp ⟨ULift.down, continuous_uliftDown⟩))
    (startFrame : track 0 = postPE sectionedAction 1 grade frame)
    (finishFrame : markIn ≫ diagram = SSet.yonedaEquiv.symm (rfMarkedFrame base X grade frame)) :
    let toZero := rfZeroRigidBarGradeInclusion base X sectioned grade ≫
      PtSSet.toSSet.map ((row).nablaZeroIso.inv)
    let mark := toZero.app (op ⦋0⦌) (rfMarkedFrame base X grade frame)
    let atZero := PtSSet.toSSet.map ((GammaSpace.nablaMap action).f 0)
    ∃ closing : Path (SSet.toTop.map atZero (vertex mark)) (vertex mark),
      ∀ time, closing time = f4_realized_return (diagram ≫ toZero) time := by
  let incl := rfZeroRigidBarGradeInclusion base X sectioned grade
  let zeroIso := PtSSet.toSSet.map ((row).nablaZeroIso.inv)
  let toZero := incl ≫ zeroIso
  let rawMark := rfMarkedFrame base X grade frame
  let atZero := PtSSet.toSSet.map ((GammaSpace.nablaMap action).f 0)
  have chart : SSet.stdSimplex.δ 1 ≫ transportEdge.{1} = endpoint 0 ≫ transportIn := by
    rw [transportEdge, ← Category.assoc, chart_start]
  have first : (SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ diagram =
      SSet.yonedaEquiv.symm (rfMarkedFrame base X grade (postPE sectionedAction 1 grade frame)) := by
    rw [chart, Category.assoc, transportEq, moving_endpoint]
    change SSet.yonedaEquiv.symm (rfMarkedFrame base X grade (track 0)) = _
    rw [startFrame]
  have nat := congrArg (fun morphism => PtSSet.toSSet.map morphism)
    (StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification.nablaZeroIso_inv_naturality action)
  simp only [Functor.map_comp] at nat
  have atMark := ConcreteCategory.congr_hom (NatTrans.congr_app nat (op ⦋0⦌)) (incl.app _ rawMark)
  change atZero.app _ (zeroIso.app _ (incl.app _ rawMark)) =
    zeroIso.app _ ((PtSSet.toSSet.map ((action).hom.app (FinPt.of 1))).app _ (incl.app _ rawMark)) at atMark
  rw [rfMarkedFrame_adams_app base adams X sectioned adamsEquiv grade frame] at atMark
  have firstZero : SSet.yonedaEquiv ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ (diagram ≫ toZero)) =
      atZero.app _ (toZero.app _ rawMark) := by
    rw [← Category.assoc, first, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact atMark.symm
  have lastZero : SSet.yonedaEquiv ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ (diagram ≫ toZero)) =
      toZero.app _ rawMark := by
    rw [← Category.assoc]
    change SSet.yonedaEquiv ((markIn ≫ diagram) ≫ toZero) = _
    rw [finishFrame, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ⟨f4_twisted_return (diagram ≫ toZero) atZero (toZero.app _ rawMark) firstZero lastZero, fun _ => rfl⟩

end StableAdams.RankOneFiberDegree.CoconeGluing

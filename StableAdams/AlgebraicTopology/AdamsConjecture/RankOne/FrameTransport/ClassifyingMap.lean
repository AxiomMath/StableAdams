module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.SectionDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.ForgettingOverZeroSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.EvaluationWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.SectionedFibrationClassification.CBar

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1)

def frameLabel (g : GK (rankOneFactors X J)) : LabCoordT (selfEqFixedSmash X) (mayGrade J) :=
  (labOf X J g, 1)

theorem frameLabel_action (g : GK (rankOneFactors X J))
    (p : PE (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop)) :
    (coefAct X J (RF.obj A)).act (frameLabel X J g) p = actP g p := by
  change actP (labGK X J (labOf X J g, 1)) p = actP g p
  rw [labGK_mk]

def frameJpm (S : RS 1) :
    (rigidBar (RF.obj A) X J S).singNerve ⟶
      (rigidK (selfEqFixedSmash X) (mayGrade J) S).singNerve :=
  (KB.kCoefForget (rigidAction (selfEqFixedSmash X) (mayGrade J) S)
    (coefToPt X J (RF.obj A)) (fun _ _ => rfl)).functor.singNerveMap ≫
      (rigCoordF (selfEqFixedSmash X) (mayGrade J) S).singNerveMap

def frameJ (S : RS 1) :
    (rigidBar (RF.obj A) X J S).singNerve ⟶
      ((mayRigSK (selfEqFixedSmash X)).sec 1 J).obj S :=
  frameJpm A X J S ≫ (rigHomW (selfEqFixedSmash X)).φ 1 J S

theorem frameJ_eq (S : RS 1) :
    frameJ A X J S = frameJpm A X J S ≫ (rigHomW (selfEqFixedSmash X)).φ 1 J S := rfl

def frameBaseJpm :
    ((higherAct (selfEqFixedSmash X) (mayGrade J)).twoSidedCat (coefAct X J (RF.obj A))).singNerve ⟶
      (rigidK (selfEqFixedSmash X) (mayGrade J) (zeroRS 1)).singNerve :=
  (KB.kCoefForget (higherAct (selfEqFixedSmash X) (mayGrade J))
    (coefToPt X J (RF.obj A)) (fun _ _ => rfl)).functor.singNerveMap ≫
      (zeroCoord (selfEqFixedSmash X) (mayGrade J)).singNerveMap

def frameBaseJ :
    ((higherAct (selfEqFixedSmash X) (mayGrade J)).twoSidedCat (coefAct X J (RF.obj A))).singNerve ⟶
      ((mayRigSK (selfEqFixedSmash X)).sec 1 J).obj (zeroRS 1) :=
  frameBaseJpm A X J ≫ (rigHomW (selfEqFixedSmash X)).φ 1 J (zeroRS 1)

def frameBaseProj (S : RS 1) :
    (rigidBar (RF.obj A) X J S).singNerve ⟶
      ((higherAct (selfEqFixedSmash X) (mayGrade J)).twoSidedCat (coefAct X J (RF.obj A))).singNerve :=
  (KB.kExtraProj (β := coefAct X J (RF.obj A)) (rigid_hα (selfEqFixedSmash X) (mayGrade J) S)).functor.singNerveMap

theorem frameJpm_square (S : RS 1) :
    frameBaseProj A X J S ≫ frameBaseJpm A X J =
      frameJpm A X J S ≫
        (rigMapE (selfEqFixedSmash X) (mayGrade J) (RigidSubset.retr (zero_le S))).singNerveMap :=
  jpm_w X (mayGrade J) S (β := coefAct X J (RF.obj A)) (coefToPt X J (RF.obj A)) (fun _ _ => rfl)

theorem frameJ_square (S : RS 1) :
    frameBaseProj A X J S ≫ frameBaseJ A X J =
      frameJ A X J S ≫ ((mayRigSK (selfEqFixedSmash X)).sec 1 J).map
        (RigidSubset.retr (zeroRS_le 1 S)) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (rigHomW (selfEqFixedSmash X)).φ 1 J (zeroRS 1))
      (frameJpm_square A X J S)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((rigHomW (selfEqFixedSmash X)).φ_natural 1 J
            (RigidSubset.retr (zeroRS_le 1 S)))).trans (Category.assoc _ _ _).symm)))

theorem frameJ_square_hc (S : RS 1) :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
      (frameBaseJ A X J)
      (((mayRigSK (selfEqFixedSmash X)).sec 1 J).map (RigidSubset.retr (zeroRS_le 1 S)))
      (frameBaseProj A X J S) (frameJ A X J S) (frameJ_square A X J S) :=
  actual_j_square_hc X 1 J S (RF.obj A)

theorem corrected_zero_bar_edge (g : GK (rankOneFactors X J))
    (p : PE (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop)) :
    let B := rigidBar (RF.obj A) X J (zeroRS 1)
    let c : RigidObCoord (selfEqFixedSmash X) (mayGrade J) (zeroRS 1) :=
      (ptVS (selfEqFixedSmash X) (mayGrade J) (zeroRS 1), 1)
    let e : B.Mor := (c, frameLabel X J g, p)
    B.src e = (c, actP g p) ∧ B.tgt e = (c, p) := by
  dsimp only
  constructor
  · change (_, (coefAct X J (RF.obj A)).act (frameLabel X J g) p) = _
    rw [frameLabel_action]
  · change (rigidAct (zeroRS 1) (_, (1 : HighU (selfEqFixedSmash X) (mayGrade J)))
      (frameLabel X J g), p) = _
    rw [rigidAct_pt]
    rfl

end StableAdams.RankOneFiberDegree

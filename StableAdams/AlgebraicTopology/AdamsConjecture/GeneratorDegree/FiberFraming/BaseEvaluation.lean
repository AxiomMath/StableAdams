module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.ClassifyingMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Diagram
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.CBar.KCK StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.RankOneFiberDegree StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.SingularCounitTriad

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (J : Vec 1)

local notation "R" => RF.obj A
local notation "P" => selfEqFixedSmash X
local notation "I" => mayGrade J
set_option quotPrecheck false in
local notation "B" => (higherAct P I).twoSidedCat (coefAct X J R)
local notation "RB" => rigidDiagram R X J

set_option quotPrecheck false in
private def frameInsert (S : RS 1) :
    KCorr.KCorrData (higherAct P I) (coefAct X J R) (rigidAction P I S) (coefAct X J R) where
  φ k := (ptVS P I S, k)
  ψ _ label := label
  Q _ coeff := coeff
  continuous_φ := continuous_const.prodMk continuous_id
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint k label := (rigidAct_pt P I S k label).symm
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

/-- Insert the pole into the actual coefficient bar. -/
def framePole (S : RS 1) : (B).singNerve ⟶ (RB).obj S :=
  (frameInsert A X J S).functor.singNerveMap

theorem framePole_proj (S : RS 1) :
    framePole A X J S ≫ frameBaseProj A X J S = 𝟙 _ := by
  unfold framePole frameBaseProj
  rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_id]
  rfl

theorem frameZero_proj_pole :
    frameBaseProj A X J (zeroRS 1) ≫ framePole A X J (zeroRS 1) = 𝟙 _ := by
  unfold framePole frameBaseProj
  rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_id]
  apply congrArg KArrowFunctor.singNerveMap
  apply KCorrK.functor_ext
  · funext point
    exact Prod.ext (Prod.ext (vs_zero_subsingleton P I _ _) rfl) rfl
  · funext arrow
    exact Prod.ext (Prod.ext (vs_zero_subsingleton P I _ _) rfl) rfl

theorem frameBaseProj_rigidRetr (S : RS 1) :
    (RB).map (retr (zeroRS_le 1 S)) ≫ frameBaseProj A X J (zeroRS 1) =
      frameBaseProj A X J S := by
  unfold frameBaseProj
  change (rigBarMap R X J (retr (zeroRS_le 1 S))).functor.singNerveMap ≫ _ = _
  rw [← KArrowFunctor.singNerveMap_comp]
  rfl

theorem frameBaseProj_framePole_zero (S : RS 1) :
    frameBaseProj A X J S ≫ framePole A X J (zeroRS 1) =
      (RB).map (retr (zeroRS_le 1 S)) := by
  rw [← frameBaseProj_rigidRetr, Category.assoc, frameZero_proj_pole]
  exact Category.comp_id _

/-- The realized evaluation into the actual RF section, with the singular counit applied. -/
def frameEvalTop (S : RS 1) : SSet.toTop.obj ((RB).obj S) ⟶ SSet.toTop.obj (((R).X.sec 1 J).obj S) :=
  SSet.toTop.map (rigidEvalAug R X J S) ≫
    sSetTopAdj.counit.app (SSet.toTop.obj (((R).X.sec 1 J).obj S))

theorem frameEvalTop_natural {S T : RS 1} (g : S ⟶ T) :
    frameEvalTop A X J S ≫ SSet.toTop.map (((R).X.sec 1 J).map g) =
      SSet.toTop.map ((RB).map g) ≫ frameEvalTop A X J T := by
  have he : (RB).map g ≫ rigidEvalAug R X J T =
      rigidEvalAug R X J S ≫ TopCat.toSSet.map (SSet.toTop.map (((R).X.sec 1 J).map g)) :=
    (rigidEvalNat R X J).naturality g
  have hc := sSetTopAdj.counit.naturality (SSet.toTop.map (((R).X.sec 1 J).map g))
  simp only [Functor.comp_map, Functor.id_map] at hc
  unfold frameEvalTop
  rw [Category.assoc, ← hc, ← Category.assoc, ← SSet.toTop.map_comp, ← he,
    SSet.toTop.map_comp, Category.assoc]

/-- Evaluation on the unrigidified base of the frame classifier, using the actual zero pole. -/
def frameBaseEvalTop : SSet.toTop.obj ((B).singNerve) ⟶
    SSet.toTop.obj (((R).X.sec 1 J).obj (zeroRS 1)) :=
  SSet.toTop.map (framePole A X J (zeroRS 1)) ≫ frameEvalTop A X J (zeroRS 1)

theorem frameEvalTop_proj (S : RS 1) :
    (rz (rretr (R).X J S)).comp (frameEvalTop A X J S).hom =
      (frameBaseEvalTop A X J).hom.comp (rz (frameBaseProj A X J S)) := by
  have key : frameEvalTop A X J S ≫ SSet.toTop.map (rretr (R).X J S) =
      SSet.toTop.map (frameBaseProj A X J S) ≫ frameBaseEvalTop A X J := by
    rw [frameEvalTop_natural A X J (retr (zeroRS_le 1 S)), frameBaseEvalTop, ← Category.assoc,
      ← SSet.toTop.map_comp, frameBaseProj_framePole_zero]
  exact congrArg TopCat.Hom.hom key

end StableAdams.PLocalStableAdamsConjecture

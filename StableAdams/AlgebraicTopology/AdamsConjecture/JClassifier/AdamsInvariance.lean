module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZeroSectionBar

import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.KSpaceGradedGammaSpace
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Gradewise

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU

open StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KCK StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.BlockQuotientDescent
open Opposite StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.MayGamma
open CategoryTheory.Limits
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.PrincipalizationUnitCorrection StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.ForwardMay
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.SectionedFibrationClassification.CBar

variable (Bpre : RigSObj.{1}) (adamsMap : Bpre ⟶ Bpre)
  (X : SmashPow.PtSSet.{1}) (hR : IsSectioned X (Constr.RF.obj Bpre))

local notation "R" => Constr.RF.obj Bpre
local notation "ψ" => Constr.RF.map adamsMap
local notation "A" => (⟨R, hR⟩ : Sectioned X)
local notation "B" => zeroRigidBarDiagram R X hR
local notation "Ymay" => mayRigSObjK (selfEqFixedSmash X)
local notation "Cmay" => (Ymay).X.zeroGamma
local notation "G" => rfZeroRigidBarGamma Bpre X hR

open private liftEvaluation from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
open private gradeDiagramDesc from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation

private abbrev mayClassifierPiece (n : ℕ) (grade : Vec n) :=
  zeroMayClassifierGrade R X grade ≫ zeroCoefficientTargetInclusion Ymay n grade

private abbrev rfMayPresheaf : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{1} :=
  (Cmay).obj ⋙ PtSSet.toSSet

private theorem mayClassifierPiece_natural {n k : ℕ} (d : FinPt.of n ⟶ FinPt.of k) (grade : Vec n) :
    zeroRigidBarMap R X hR d grade ≫ mayClassifierPiece Bpre X k (MonoidGamma.push d grade) =
      mayClassifierPiece Bpre X n grade ≫ (rfMayPresheaf X).map d := by
  let targetGrade := MonoidGamma.push d grade
  let j := zeroMayClassifierGrade R X grade
  let j' := zeroMayClassifierGrade R X targetGrade
  let i := zeroCoefficientTargetInclusion Ymay n grade
  let i' := zeroCoefficientTargetInclusion Ymay k targetGrade
  let b : ((Ymay).X.sec n grade).obj (zeroRS n) ⟶
      ((Ymay).X.sec k targetGrade).obj (zeroRS k) :=
    SectionMaps.baseAct (mayRigSK (selfEqFixedSmash X)) d grade
  let t := (rfMayPresheaf X).map d
  let c := zeroRigidBarMap R X hR d grade
  have hIncl : b ≫ i' = i ≫ t := by
    change SectionMaps.baseAct (Ymay).X d grade ≫
        zeroCoefficientTargetInclusion Ymay k targetGrade =
      zeroCoefficientTargetInclusion Ymay n grade ≫ PtSSet.toSSet.map ((Cmay).obj.map d)
    exact zeroCoefficientTargetInclusion_natural Ymay d grade
  have hGrade : c ≫ j' = j ≫ b :=
    zero_may_classifier_grade_natural R X hR d grade
  change c ≫ (j' ≫ i') = (j ≫ i) ≫ t
  calc
    _ = (c ≫ j') ≫ i' := (Category.assoc c j' i').symm
    _ = (j ≫ b) ≫ i' := congrArg (· ≫ i') hGrade
    _ = j ≫ (b ≫ i') := Category.assoc j b i'
    _ = j ≫ (i ≫ t) := congrArg (j ≫ ·) hIncl
    _ = _ := (Category.assoc j i t).symm

private abbrev rfMayGradeFibre (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (grade : Vec Y.n) : SSet.{1} :=
  (rigidBar R X grade (zeroRS Y.n)).singNerve

private def splitRFMayGrade (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) :
    ((B).obj Y).obj K → Σ grade : Vec Y.n, (rfMayGradeFibre Bpre X Y grade).obj K :=
  fun x ↦ x

private def rfMayClassifierUnpointed : B ⟶ rfMayPresheaf X :=
  gradeDiagramDesc (fun Y ↦ Vec Y.n) (rfMayGradeFibre Bpre X) (splitRFMayGrade Bpre X hR)
    (fun _ {_K _L} _ _ ↦ rfl)
    (fun d grade ↦ MonoidGamma.push d grade)
    (fun {Y Z} d grade ↦ zeroRigidBarMap R X hR (m := Y.n) (n := Z.n) d grade)
    (fun _ _ _ ↦ rfl)
    (fun Y grade ↦ mayClassifierPiece Bpre X Y.n grade)
    (fun {Y Z} d grade ↦ mayClassifierPiece_natural Bpre X hR (n := Y.n) (k := Z.n) d grade)

/-- The original strict RF-to-May classifier, with the checked ForwardAdams parameters. -/
def rfZeroRigidBarMayClassifier : G ⟶ Cmay :=
  ObjectProperty.homMk (liftEvaluation (rfMayClassifierUnpointed Bpre X hR) (Cmay).property)

theorem original_rf_may_classifier_adams (hψ : RigSObj.IsEquiv ψ) :
    rfZeroRigidBarGammaAdams Bpre adamsMap X hR hψ ≫
        rfZeroRigidBarMayClassifier Bpre X hR =
      rfZeroRigidBarMayClassifier Bpre X hR := by
  let f : A ⟶ A := StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence ψ hψ
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y ↦ ext_of_toSSet ?_)
  change PtSSet.toSSet.map (liftHom _ _ ≫ liftHom _ _) = PtSSet.toSSet.map (liftHom _ _)
  simp only [Functor.map_comp, toSSet_map_liftHom]
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨grade, x⟩
  have h := congrArg (· ≫ zeroCoefficientTargetInclusion Ymay Y.n grade)
    (zero_may_classifier_grade_post X f grade)
  exact RigS.appEq ((Category.assoc _ _ _).symm.trans h) K x

end StableAdams.SectionedFibrationClassification.CBar

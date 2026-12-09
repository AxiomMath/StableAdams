module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.BaseEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Classifier
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LevelOneGradeClassifier
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LevelOne
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.RankOneFiberDegree StableAdams.RankOneFiberDegree.CoconeGluing StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

theorem srcCmp_natural_underlying {B C : GammaSpace.{1}} (f : B ⟶ C) :
    PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp B) ≫
        PtSSet.toSSet.map ((Spectrum.qFunctor.map (nablaFunctor.map f)).f 0) =
      PtSSet.toSSet.map (f.hom.app (FinPt.of 1)) ≫ PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp C) := by
  simpa only [Functor.map_comp] using
    (congrArg PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp_natural f)).symm

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (hR : IsSectioned X (RF.obj A))
  (grade : Vec 1)

local notation "MayZero" => (mayRigSObjK (selfEqFixedSmash X)).X.zeroGamma

/-- On the rank-`grade` summand of the corrected bar, the level-one classifier followed by the
Segal comparison is the rigid-bar classifier at zero support followed by the Segal comparison. -/
theorem classicalUnaryJ_segalGrade :
    rfZeroRigidBarGradeInclusion A X hR grade ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp (rfZeroRigidBarGamma A X hR)) ≫
      PtSSet.toSSet.map ((Spectrum.qFunctor.map
        (nablaFunctor.map (rfZeroRigidBarMayClassifier A X hR))).f 0) =
    frameJ A X grade (zeroRS 1) ≫
      zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade ≫
      PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp MayZero) := by
  rw [srcCmp_natural_underlying (rfZeroRigidBarMayClassifier A X hR)]
  have h := unaryClassifier_grade A X hR grade
  rw [zeroMayClassifierGrade_eq_frameJ] at h
  simpa only [Category.assoc] using
    congrArg (· ≫ PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp MayZero)) h

end StableAdams.PLocalStableAdamsConjecture

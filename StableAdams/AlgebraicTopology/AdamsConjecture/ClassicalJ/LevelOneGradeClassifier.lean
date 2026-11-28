module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Classifier
import all StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.BaseEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Gradewise
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LocalizedBorelBundle

@[expose] public section

/-!
The unary Borel comparison and the strict classifier of the classical row
use the same grading summands of the corrected zero bar.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.RankOneFiberDegree
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.RankOneFiberDegree.CoconeGluing

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

open private rfMayClassifierUnpointed from StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (hR : IsSectioned X (RF.obj A))
  (grade : Vec 1)

set_option maxHeartbeats 800000 in
/-- The unary component of the strict `Γ`-map evaluates on each corrected-bar grade
by the grade classifier followed by its inclusion into the zero bar. -/
theorem unaryClassifier_grade :
    rfZeroRigidBarGradeInclusion A X hR grade ≫
      PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier A X hR).hom.app (FinPt.of 1)) =
    zeroMayClassifierGrade (RF.obj A) X grade ≫
      zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade := by
  have underlying :
      PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier A X hR).hom.app (FinPt.of 1)) =
        (rfMayClassifierUnpointed A X hR).app (FinPt.of 1) :=
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toSSet_map_liftHom _ _
  rw [underlying]
  refine NatTrans.ext (funext fun simplex => ConcreteCategory.hom_ext _ _ ?_)
  intro point
  rfl

/-- Inserting the zero-support pole identifies the base classifying map with the
unary component of the literal `Γ`-classifier. -/
theorem unaryClassifier_frameBase :
    framePole A X grade (zeroRS 1) ≫ rfZeroRigidBarGradeInclusion A X hR grade ≫
      PtSSet.toSSet.map ((rfZeroRigidBarMayClassifier A X hR).hom.app (FinPt.of 1)) =
    frameBaseJ A X grade ≫
      zeroCoefficientTargetInclusion (mayRigSObjK (selfEqFixedSmash X)) 1 grade := by
  rw [unaryClassifier_grade, ← Category.assoc, ← frameBaseJ_eq_zeroMayClassifierGrade]

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

end StableAdams.PLocalStableAdamsConjecture

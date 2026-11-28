module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.IntegralRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.RankInvariance

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
open private sgGrade gradeLevel recoverDiscrete SR natRecoveryUnderlying zeroRigidBarEvalPiece_grade
  from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
open private liftEvaluation from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (h : IsSectioned X (RF.obj A))

/-- Evaluation on the singular zero row reads the original corrected-bar grade. -/
theorem rfZeroRigidBarGammaEval_grade :
    rfZeroRigidBarGammaEval A X h ≫ zeroRigidBarEvaluationTargetGrade A =
      gradeHom (originalRFZeroGradedGamma A X h) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Y => ?_))
  obtain ⟨n⟩ := Y
  apply ext_of_toSSet
  let R := RF.obj A
  let Y := FinPt.of n
  change PtSSet.toSSet.map (((rfZeroRigidBarGammaEval A X h).hom.app Y) ≫
    ((zeroRigidBarEvaluationTargetGrade A).hom.app Y)) = _
  rw [Functor.map_comp]
  have ev : PtSSet.toSSet.map ((rfZeroRigidBarGammaEval A X h).hom.app Y) =
      (zeroRigidBarEvaluation R X h).app Y := toSSet_map_liftHom _ _
  have target : PtSSet.toSSet.map ((zeroRigidBarEvaluationTargetGrade A).hom.app Y) =
      SR.map (gradeLevel R n) ≫ recoverDiscrete _ := by
    change PtSSet.toSSet.map
      ((sgGrade R).hom.app Y ≫ (correctedZeroNaturalGradeRecovery.{1}).hom.app Y) = _
    rw [Functor.map_comp]
    change SR.map (gradeLevel R n) ≫ PtSSet.toSSet.map (liftHom (natRecoveryUnderlying.app Y) _) = _
    rw [toSSet_map_liftHom]
    rfl
  rw [ev, target]
  refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨I, x⟩
  exact zeroRigidBarEvalPiece_grade R X n I K x

private abbrev comparisonRank :=
  zeroRigidBarEvaluationTargetGrade A ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt

private abbrev hoGamma {B C : GammaSpace.{1}} (f : B ⟶ C) :=
  Ho.map (GammaSpace.nablaMap f)

private theorem hoGamma_comp {B C D : GammaSpace.{1}} (f : B ⟶ C) (g : C ⟶ D) :
    hoGamma f ≫ hoGamma g = hoGamma (f ≫ g) :=
  (Ho.map_comp _ _).symm.trans (congrArg Ho.map (nablaFunctor.map_comp f g).symm)

/-- The corrected-bar resolution of the original row is an isomorphism over integral rank. -/
theorem zeroSectionToZeroRigidBarIso_integralRank :
    (zeroSectionToZeroRigidBarIso A X h).hom ≫ Ho.map (zeroSpectrumIntegralRank (originalRFZeroGradedGamma A X h)) =
      Ho.map (zeroSpectrumIntegralRank (RF.obj A).X.zeroGraded) := by
  have e : (rfEvalIso A X h).hom ≫ hoGamma (comparisonRank A) =
      Ho.map (zeroSpectrumIntegralRank (originalRFZeroGradedGamma A X h)) := by
    change hoGamma (rfZeroRigidBarGammaEval A X h) ≫ _ = _
    rw [hoGamma_comp]
    exact congrArg hoGamma ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt) (rfZeroRigidBarGammaEval_grade A X h)))
  have unit : (rfUnitIso A).hom ≫ hoGamma (comparisonRank A) =
      Ho.map (zeroSpectrumIntegralRank (RF.obj A).X.zeroGraded) := by
    change hoGamma (uB _) ≫ _ = _
    rw [hoGamma_comp]
    exact congrArg hoGamma ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt) (zeroRigidBarEvaluationUnit_grade A)))
  rw [← e]
  simpa only [zeroSectionToZeroRigidBarIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc] using unit

/-- The literal stable May classifier carries the integral rank of its original source row. -/
theorem stableMayClassifier_integralRank :
    stableMayClassifier A X h ≫ Ho.map (zeroSpectrumIntegralRank (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded) =
      Ho.map (zeroSpectrumIntegralRank (RF.obj A).X.zeroGraded) := by
  rw [stableMayClassifier, Category.assoc, ← Ho.map_comp, rfZeroRigidBarMayClassifier_integralRank]
  exact zeroSectionToZeroRigidBarIso_integralRank A X h

end StableAdams.PLocalStableAdamsConjecture

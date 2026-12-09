module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.IntegralRank
import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Gradewise
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.Coherent

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (h : IsSectioned X (RF.obj A))

/-- The grading on the original pointed RF bar reads the index of each coproduct summand. -/
def originalRFZeroGradedGamma : GradedGamma.{1} where
  E := rfZeroRigidBarGamma A X h
  grade := fun _ _ x => x.1
  grade_map := fun _ {_ _} _ _ => rfl
  grade_act := fun {_ _} _ _ _ => rfl

/-- The original strict May classifier preserves the grade vector at every simplex. -/
def rfZeroRigidBarMayClassifier_graded :
    GradedHom (originalRFZeroGradedGamma A X h) (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded where
  f := rfZeroRigidBarMayClassifier A X h
  grade_f := by
    intro n K x
    obtain ⟨I, x⟩ := x
    let R := mayRigSObjK (selfEqFixedSmash X)
    let y := (zeroMayClassifierGrade (RF.obj A) X I).app K x
    exact ((zSecIso R n I).hom.app K y).2

/-- After applying Segal's spectrum construction the same classifier commutes with integral rank. -/
theorem rfZeroRigidBarMayClassifier_integralRank :
    GammaSpace.nablaMap (rfZeroRigidBarMayClassifier A X h) ≫
        zeroSpectrumIntegralRank (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded =
      zeroSpectrumIntegralRank (originalRFZeroGradedGamma A X h) :=
  zeroSpectrumIntegralRank_natural (rfZeroRigidBarMayClassifier_graded A X h)

end StableAdams.PLocalStableAdamsConjecture

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.EvenPicardCoefficientMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.IntegralRank
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EvenPicardSpectrum StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegralGrading StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

open private coefficient_square onIso from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK

/-- In the chosen integral coefficient model the stable rank is the Segal grading rank. -/
theorem placLiftedHZRankEquiv_zeroSpectrumIntegralRank (G : GradedGamma.{1})
    (x : G.E.nabla.stableHomotopyGroup 0) :
    placLiftedHZRankEquiv (stableHomotopyGroupHoMap 0 (Ho.map (zeroSpectrumIntegralRank G)) x) =
      gradingRank G x := by
  let f := nablaFunctor.map coefficientIso.inv
  let r := zeroSpectrumIntegralRank G
  have square : Ho.map r ≫ Ho.map f = Ho.map (integerGradeSpectrum G) := by
    refine (Ho.map_comp r f).symm.trans ?_
    apply congrArg Ho.map
    change zeroSpectrumIntegralRank G ≫ nablaFunctor.map coefficientIso.inv = _
    rw [coefficient_square]
    let e := nablaFunctor.mapIso coefficientIso
    exact (Category.assoc (integerGradeSpectrum G) e.hom e.inv).trans
      ((congrArg (integerGradeSpectrum G ≫ ·) e.hom_inv_id).trans (Category.comp_id _))
  have eq := ConcreteCategory.congr_hom ((stableHomotopyGroupHoMap_comp 0 (Ho.map r) (Ho.map f)).symm.trans
    ((congrArg (stableHomotopyGroupHoMap 0) square).trans (stableHomotopyGroupHoMap_ofSpectrumMap 0 _))) x
  exact congrArg integerRank eq

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- Transport the original May rank coordinate to all virtual components of the even Picard spectrum. -/
def placIntegralRankViaMayEquiv :
    (evenPicardSpectrum p).stableHomotopyGroup 0 ≃+ ℤ :=
  letI := placMayRoof_isIso p
  (onIso (asIso (mayToEvenPicardHo p)).symm).trans (mayZeroSectionSpectrumIntegralRankEquiv (singularLocalTwoSphere p))

theorem placIntegralRankViaMayEquiv_apply (y : (evenPicardSpectrum p).stableHomotopyGroup 0) :
    placIntegralRankViaMayEquiv p y =
      placLiftedHZRankEquiv (stableHomotopyGroupHoMap 0 (placIntegralRankViaMay p) y) := by
  let := placMayRoof_isIso p
  let G := (StableAdams.ConnectiveComplexKTheory.MayGamma.BGXX (singularLocalTwoSphere p)).X.zeroGraded
  let z := stableHomotopyGroupHoMap 0 (inv (mayToEvenPicardHo p)) y
  have eq := ConcreteCategory.congr_hom
    (stableHomotopyGroupHoMap_comp 0 (inv (mayToEvenPicardHo p)) (Ho.map (zeroSpectrumIntegralRank G))) y
  exact (placLiftedHZRankEquiv_zeroSpectrumIntegralRank G z).symm.trans (congrArg placLiftedHZRankEquiv eq.symm)

end StableAdams.PLocalStableAdamsConjecture

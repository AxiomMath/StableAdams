module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegralGrading
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private theorem coefficient_square (G : GradedGamma.{1}) :
    zeroSpectrumIntegralRank G = integerGradeSpectrum G ≫ GammaSpace.nablaMap coefficientIso.hom := by
  change nablaFunctor.map _ = nablaFunctor.map _ ≫ nablaFunctor.map _
  rw [← nablaFunctor.map_comp]
  apply congrArg nablaFunctor.map
  rw [natGradeLiftIso_cast,← Category.assoc]
  apply congrArg (· ≫ coefficientIso.hom)
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun _ => rfl)))

private def onIso {A B : Spectrum.{1}} (e : Ho.obj A ≅ Ho.obj B) :
    A.stableHomotopyGroup 0 ≃+ B.stableHomotopyGroup 0 :=
  (((stableGroupHoFac 0).app A).symm ≪≫ (stableGroupHo 0).mapIso e ≪≫
    (stableGroupHoFac 0).app B).addCommGroupIsoToAddEquiv

variable (p : ℕ) [Fact p.Prime]

/-- Virtual rank in the source of the stable J map, normalized on the localized
classical row before passing to the selected rank pullback. -/
def placKuIntegralRankEquiv : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 0 ≃+ ℤ :=
  (onIso (localizedRowRankPullbackIso p analyticBaseVertex).symm).trans
    (localizedGL_zero_gradingRankEquiv p analyticBaseVertex)

/-- Read the literal lifted integral Eilenberg–Mac Lane target in its integer coordinate. -/
def placLiftedHZRankEquiv : liftedIntegerGamma.nabla.stableHomotopyGroup 0 ≃+ ℤ :=
  (onIso (Ho.mapIso (nablaFunctor.mapIso coefficientIso.symm))).trans integerRank

private theorem square_cancel {C : Type*} [Category* C] {A B D F : C}
    (e : A ≅ B) (k : D ≅ F) (r : B ⟶ F) (v : A ⟶ D)
    (h : e.hom ≫ r = v ≫ k.hom) : r ≫ k.inv = e.inv ≫ v := by
  apply (cancel_epi e.hom).1
  rw [← Category.assoc,h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]

private theorem rank_square :
    kuUnderlineToHZ p ≫ Ho.map (nablaFunctor.map coefficientIso.inv) =
      (localizedRowRankPullbackIso p analyticBaseVertex).inv ≫
        Ho.map (integerGradeSpectrum (localizedRowZeroGraded p analyticBaseVertex)) := by
  let G := localizedRowZeroGraded p analyticBaseVertex
  apply square_cancel (localizedRowRankPullbackIso p analyticBaseVertex) (Ho.mapIso (nablaFunctor.mapIso coefficientIso))
  exact (localizedRowRankPullbackIso_integral p analyticBaseVertex).trans
    ((congrArg Ho.map (coefficient_square G)).trans (Ho.map_comp _ _))

theorem placKuIntegralRankEquiv_apply (x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 0) :
    placKuIntegralRankEquiv p x = placLiftedHZRankEquiv (stableHomotopyGroupHoMap 0 (kuUnderlineToHZ p) x) := by
  let G := localizedRowZeroGraded p analyticBaseVertex
  let e := localizedRowRankPullbackIso p analyticBaseVertex
  let f := nablaFunctor.map coefficientIso.inv
  let g := integerGradeSpectrum G
  have h := ((stableHomotopyGroupHoMap_comp 0 (kuUnderlineToHZ p) (Ho.map f)).symm.trans
    (congrArg (stableHomotopyGroupHoMap 0) (rank_square p))).trans
      (stableHomotopyGroupHoMap_comp 0 e.inv (Ho.map g))
  have v := ConcreteCategory.congr_hom h x
  have hg := ConcreteCategory.congr_hom (stableHomotopyGroupHoMap_ofSpectrumMap 0 g)
    ((stableHomotopyGroupHoMap 0 e.inv) x)
  exact congrArg integerRank (hg.symm.trans v.symm)

end StableAdams.PLocalStableAdamsConjecture

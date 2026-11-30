module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.CBar StableAdams.AlgebraicPermutativeCategories

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private abbrev rfRank (A : RigSObj.{1}) := Ho.map (zeroSpectrumIntegralRank (RF.obj A).X.zeroGraded)

private theorem gradedRank_natural {A B : GradedGamma.{1}} (f : GradedHom A B) :
    Ho.map (GammaSpace.nablaMap f.f) ≫ Ho.map (zeroSpectrumIntegralRank B) =
      Ho.map (zeroSpectrumIntegralRank A) :=
  (Ho.map_comp _ _).symm.trans (congrArg Ho.map (zeroSpectrumIntegralRank_natural f))

private theorem reverse {C : Type*} [Category* C] {A B D : C} (e : A ≅ B)
    (f : A ⟶ D) (g : B ⟶ D) (h : e.hom ≫ g = f) : e.inv ≫ f = g := by
  rw [← h,Iso.inv_hom_id_assoc]

/-- Every allowed zero-section comparison preserves the actual lifted integer grading. -/
theorem IsZeroSectionZigzag.integralRank {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e) :
    e.hom ≫ rfRank B = rfRank A := by
  induction h with
  | rel g hg => exact gradedRank_natural (zN (RF.map g))
  | refl A => exact Category.id_comp _
  | symm _ ih => exact reverse _ _ _ ih
  | trans _ _ ih jk => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) jk).trans ih)

private theorem conjugate_over {C : Type*} [Category* C] {A B D : C} (s : A ≅ B)
    (a : A ⟶ A) (r : B ⟶ D) (t : A ⟶ D) (hs : s.hom ≫ r = t) (ha : a ≫ t = t) :
    (s.inv ≫ a ≫ s.hom) ≫ r = r := by
  simp only [Category.assoc,hs,ha]
  exact reverse s _ _ hs

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bcl" => PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)

private theorem classical_rank :
    (kuIsoLocalizedBGL p).inv ≫ kuUnderlineToHZ p = rfRank Bcl := by
  apply (cancel_epi (classicalRowUnitIso p).hom).1
  exact (kuIsoLocalizedBGL_integral p).trans (gradedRank_natural (zN (ηR.app Bcl))).symm

theorem fractureToKuIso_integral_of_zigzag {e} (he : IsZeroSectionZigzag Bfrac Bcl e) :
    (fractureToKuIsoOfRow p q e).hom ≫ kuUnderlineToHZ p = rfRank Bfrac :=
  (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (classical_rank p)).trans he.integralRank)

/-- The Adams action in Theorem 5.12 preserves integral virtual rank for every admitted ladder. -/
theorem placConjAdams_integral {e} (he : IsZeroSectionZigzag Bfrac Bcl e) :
    hoConjugate (fractureAdamsOperation p q) (fractureToKuIsoOfRow p q e) ≫ kuUnderlineToHZ p = kuUnderlineToHZ p := by
  let s := fractureToKuIsoOfRow p q e
  have hs := fractureToKuIso_integral_of_zigzag p q he
  have ha : Ho.map (fractureAdamsOperation p q) ≫ rfRank Bfrac = rfRank Bfrac :=
    segalAdams_integral p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
      (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  exact conjugate_over s _ _ _ hs ha

theorem placConjAdams_piZero {e} (he : IsZeroSectionZigzag Bfrac Bcl e)
    (x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 0) :
    stableHomotopyGroupHoMap 0 (hoConjugate (fractureAdamsOperation p q) (fractureToKuIsoOfRow p q e)) x = x := by
  apply (placKuIntegralRankEquiv p).injective
  simp only [placKuIntegralRankEquiv_apply]
  apply congrArg placLiftedHZRankEquiv
  let a := hoConjugate (fractureAdamsOperation p q) (fractureToKuIsoOfRow p q e)
  have h := (stableHomotopyGroupHoMap_comp 0 a (kuUnderlineToHZ p)).symm.trans
    (congrArg (stableHomotopyGroupHoMap 0) (placConjAdams_integral p q he))
  exact ConcreteCategory.congr_hom h x

end StableAdams.PLocalStableAdamsConjecture

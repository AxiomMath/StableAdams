module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
import all StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.IntegralRank
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsEquivariantObject

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover

open private castGamma from StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace
open private sgGrade from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
open private derivedZeroIso from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
open private derivedZeroIso_rank from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev Q := RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q

private theorem uB_grade_natural (R : RigSObj.{1}) :
    uB R.X.zeroGamma ≫ sgGrade R =
      gradeHom R.X.zeroGraded ≫ uB natU.{1} := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y => ?_)
  change uF.app _ ≫ sgF.map ((gradeHom R.X.zeroGraded).hom.app Y) =
    (gradeHom R.X.zeroGraded).hom.app Y ≫ uF.app _
  exact (uF.naturality ((gradeHom R.X.zeroGraded).hom.app Y)).symm

private theorem uB_grade_recovery :
    uB natU.{1} ≫ correctedZeroNaturalGradeRecovery.{1} = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y => StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.ext_of_toSSet ?_)
  change PtSSet.toSSet.map ((uB natU.{1}).hom.app Y ≫
    (correctedZeroNaturalGradeRecovery.{1}).hom.app Y) =
    PtSSet.toSSet.map (𝟙 (natU.{1}.obj.obj Y))
  rw [PtSSet.toSSet.map_comp, PtSSet.toSSet.map_id]
  exact correctedZeroNaturalGradeRecovery_unit Y

theorem zeroRigidBarEvaluationUnit_grade (A : RigSObj.{1}) :
    uB (RF.obj A).X.zeroGamma ≫ zeroRigidBarEvaluationTargetGrade A =
      gradeHom (RF.obj A).X.zeroGraded := by
  unfold zeroRigidBarEvaluationTargetGrade
  rw [← Category.assoc, uB_grade_natural, Category.assoc, uB_grade_recovery, Category.comp_id]

private abbrev rho (B : GammaSpace.{1}) (r : B ⟶ liftedIntegerGamma) :=
  Q.map (GammaSpace.nablaMap r)

theorem rigidZeroDerivedRankWitness {A B : RigSObj.{1}} (h : RigSObj.WeaklyEquivalent A B) :
    ∃ e : Q.obj A.X.zeroGamma.nabla ≅ Q.obj B.X.zeroGamma.nabla,
      e.hom ≫ Q.map (zeroSpectrumIntegralRank B.X.zeroGraded) =
        Q.map (zeroSpectrumIntegralRank A.X.zeroGraded) := by
  induction h with
  | rel A B hr =>
    obtain ⟨f, hf⟩ := hr
    let z := RigSHom.zeroNatGraded (show RigSHom A.X B.X from f)
    let hz : GammaSpace.IsLevelWeakEquivalence z.f.hom := zeroNat_levelWeak_of_rigidEquiv f hf
    exact ⟨derivedZeroIso z hz, derivedZeroIso_rank z hz⟩
  | refl A => exact ⟨Iso.refl _, Category.id_comp _⟩
  | symm A B _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e.symm, (Iso.inv_comp_eq e).2 he.symm⟩
  | trans A B C _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    refine ⟨e ≪≫ f, ?_⟩
    rw [Iso.trans_hom, Category.assoc, hf]
    exact he

private abbrev rowInput (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) : RigSObj.{1} :=
  componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) e)

end StableAdams.SectionedFibrationClassification.CBar

open Simplicial AlgebraicGeometry MonoidalCategory
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

namespace StableAdams.SectionedFibrationClassification.CBar

section AdamsTop

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

private abbrev adamsInput : RigSObj.{1} :=
  afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃)

end AdamsTop

end StableAdams.SectionedFibrationClassification.CBar

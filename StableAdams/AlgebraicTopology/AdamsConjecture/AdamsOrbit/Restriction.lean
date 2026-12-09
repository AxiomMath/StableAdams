module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Classifier
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SequentialDerivedCoequalizer StableAdams.SectionedFibrationClassification.CBar

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "emb" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "mp" => completedPointBaseVertex p
local notation "ms" => pairingBaseVertex p
local notation "me" => etaleBaseVertex p
local notation "A" => arithmeticFractureBGL p emb mp ms me me me
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "ha" => fractureAdamsOperation_isEquiv p q hpq
local notation "R" => (Constr.RF.obj A).X.zeroGamma
local notation "B" => rfZeroRigidBarGamma A X hR
local notation "jEval" => rfZeroRigidBarGammaEval A X hR
local notation "bAdams" => barAdams p emb mp ms me me me X hR ha
local notation "bPair" => barPairHom p emb mp ms me me me X hR ha

private def selectedFromLiteralRF :
    Ho.obj ((R).nabla : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}) :=
  segalSelectedIso p emb mp ms ms ms me me me (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id

private def literalRFUnitIso :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (GammaSpace.nablaMap (uB R))
    (RelativeCategoryHammocks.levelWeak_le_stableWeak (nabla_isLevelWeakEquivalence (uB R) (uB_weak R)))

private def literalCorrectedBarEvaluationIso :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (GammaSpace.nablaMap jEval)
    (RelativeCategoryHammocks.levelWeak_le_stableWeak (nabla_isLevelWeakEquivalence jEval
      (original_rf_zero_gamma_eval_level_weak A X hR)))

/-- The fixed selected rank spectrum compared to the literal corrected bar. -/
def originalJSelectedCorrectedBarIso :
    Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ≅ Ho.obj ((B).nabla : Spectrum.{1}) :=
  (selectedFromLiteralRF p q hpq).symm ≪≫
    (literalRFUnitIso p q ≪≫ (literalCorrectedBarEvaluationIso p q hpq).symm)

theorem originalJSelectedCorrectedBar_preOrbit :
    kuOrbitInclMarked p q hpq ≫ (jOrbitIsoConcrete p q hpq).hom =
      (originalJSelectedCorrectedBarIso p q hpq).hom ≫ homotopyOrbitInclusion bAdams := by
  let e := selectedFromLiteralRF p q hpq
  let u := literalRFUnitIso p q
  let v := literalCorrectedBarEvaluationIso p q hpq
  let i := originalJSelectedCorrectedBarIso p q hpq
  let orbitIso := jOrbitIsoConcrete p q hpq
  let common := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (derivedFunctor.map bPair)
    (barPairHom_weak p emb mp ms me me me X hR ha)
  let leg := Ho.map (derivedFunctor.map bPair)
  let incl := homotopyOrbitInclusion bAdams
  let inclSing := homotopyOrbitInclusion (nablaAdams (singAdams p emb mp ms me me me))
  have hi : i.hom ≫ Ho.map (GammaSpace.nablaMap jEval) =
      e.inv ≫ Ho.map (GammaSpace.nablaMap (uB R)) := by
    change (e.inv ≫ (u.hom ≫ v.inv)) ≫ v.hom = e.inv ≫ u.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hLeft : kuOrbitInclMarked p q hpq ≫ (orbitIso.hom ≫ leg) =
      e.inv ≫ Ho.map (GammaSpace.nablaMap (uB R)) ≫ inclSing :=
    homotopyOrbitInclusionOfIso_jOrbitIso p emb mp ms me me me X hR ha e
  have hEval : incl ≫ leg = Ho.map (GammaSpace.nablaMap jEval) ≫ inclSing :=
    barOrbitIncl_eval p emb mp ms me me me X hR ha
  have hRight : (i.hom ≫ incl) ≫ leg =
      e.inv ≫ Ho.map (GammaSpace.nablaMap (uB R)) ≫ inclSing := by
    calc
      _ = i.hom ≫ (incl ≫ leg) := Category.assoc _ _ _
      _ = i.hom ≫ (Ho.map (GammaSpace.nablaMap jEval) ≫ inclSing) :=
        congrArg (i.hom ≫ ·) hEval
      _ = (i.hom ≫ Ho.map (GammaSpace.nablaMap jEval)) ≫ inclSing :=
        (Category.assoc _ _ _).symm
      _ = (e.inv ≫ Ho.map (GammaSpace.nablaMap (uB R))) ≫ inclSing :=
        congrArg (· ≫ inclSing) hi
      _ = _ := Category.assoc _ _ _
  apply (cancel_mono common.hom).1
  change (kuOrbitInclMarked p q hpq ≫ orbitIso.hom) ≫ leg = (i.hom ≫ incl) ≫ leg
  exact ((Category.assoc _ _ _).trans hLeft).trans hRight.symm

/-- The literal orbit restriction computes to the corrected RF-to-May classifier. -/
theorem originalJMarkedMayPhi_selected_base :
    kuOrbitInclMarked p q hpq ≫ homotopyOrbitMayClassifier p q hpq =
      (originalJSelectedCorrectedBarIso p q hpq).hom ≫
        Ho.map (GammaSpace.nablaMap (rfZeroRigidBarMayClassifier A X hR)) := by
  let e := jOrbitIsoConcrete p q hpq
  let h := homotopyOrbitMayClassifier p q hpq
  let i := (originalJSelectedCorrectedBarIso p q hpq).hom
  let pre := kuOrbitInclMarked p q hpq
  let b := homotopyOrbitInclusion bAdams
  have hBase : b ≫ (e.inv ≫ h) = Ho.map (GammaSpace.nablaMap (rfZeroRigidBarMayClassifier A X hR)) :=
    homotopyOrbitMayClassifier_bar_base p q hpq
  calc
    _ = pre ≫ (e.hom ≫ (e.inv ≫ h)) :=
      congrArg (pre ≫ ·) (Iso.hom_inv_id_assoc e h).symm
    _ = (pre ≫ e.hom) ≫ (e.inv ≫ h) := (Category.assoc _ _ _).symm
    _ = (i ≫ b) ≫ (e.inv ≫ h) :=
      congrArg (· ≫ (e.inv ≫ h)) (originalJSelectedCorrectedBar_preOrbit p q hpq)
    _ = i ≫ (b ≫ (e.inv ≫ h)) := Category.assoc _ _ _
    _ = _ := congrArg (i ≫ ·) hBase

end StableAdams.PLocalStableAdamsConjecture

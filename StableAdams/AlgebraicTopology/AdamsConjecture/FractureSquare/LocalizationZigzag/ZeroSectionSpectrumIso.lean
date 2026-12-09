module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bcl" => PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)

private abbrev rungIso {A B : RigSObj.{1}} {g : A ⟶ B} (hg : RigSObj.IsEquiv g) :=
  rfZeroMapIso g (isEquiv_RF_map hg)

private def paperRFZeroLadderData :
    { comparison : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅
        Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) //
      IsZeroSectionZigzag Bfrac Bcl comparison } := by
  obtain ⟨stepEt, stepTop, stepLift, stepReal, stepCancel, stepSrc, stepZig, stepSrcTop, stepLoc⟩ :=
    AdamsLadder.fracture_square_pLocTop_noVtx (p := p)
      (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS₁ := pairingBaseVertex p) (eS := pairingBaseVertex p)
      (eS₃ := pairingBaseVertex p) (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (v := StableAdams.RankOneFiberDegree.canonicalPaperPoint p) (eH₁ := markH p) (eH := markH p)
      (eH₃ := markH p) (eL₁ := markL p) (eL := markL p) (eL₃ := markL p)
      (eR₁ := markR p) (eR := markR p) (eR₃ := markR p)
      (e0 := mark0) (eT := analyticBaseVertex) (hz := zWeak_actual p)
      (hαS := alphaWeak_SN_actual p) (hαE := alphaWeak_EN_actual p)
      (hαG := alphaWeak_DGL_actual p) (hpq := hpq)
      (hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      (eT₁ := analyticBaseVertex) (eT₃ := analyticBaseVertex) (hzT := StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id)
  refine ⟨(rungIso stepEt).symm ≪≫ (rungIso stepTop ≪≫ ((rungIso stepLift).symm ≪≫
    (rungIso stepReal ≪≫ (rungIso stepCancel ≪≫ ((rungIso stepSrc).symm ≪≫
      (rungIso stepZig ≪≫ ((rungIso stepSrcTop).symm ≪≫ rungIso stepLoc))))))), ?_⟩
  exact (IsZeroSectionZigzag.rel _ stepEt).symm.trans <|
    (IsZeroSectionZigzag.rel _ stepTop).trans <|
    (IsZeroSectionZigzag.rel _ stepLift).symm.trans <|
    (IsZeroSectionZigzag.rel _ stepReal).trans <|
    (IsZeroSectionZigzag.rel _ stepCancel).trans <|
    (IsZeroSectionZigzag.rel _ stepSrc).symm.trans <|
    (IsZeroSectionZigzag.rel _ stepZig).trans <|
    (IsZeroSectionZigzag.rel _ stepSrcTop).symm.trans (IsZeroSectionZigzag.rel _ stepLoc)

/-- The actual nine-rung comparison of the paper's marked models, rather
than a choice from the proposition that some RF zigzag exists. -/
def paperRFZeroLadderIso :
    Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) :=
  (paperRFZeroLadderData p q hpq).val

theorem paperRFZeroLadderIso_zigzag : IsZeroSectionZigzag Bfrac Bcl (paperRFZeroLadderIso p q hpq) :=
  (paperRFZeroLadderData p q hpq).property

end StableAdams.PLocalStableAdamsConjecture

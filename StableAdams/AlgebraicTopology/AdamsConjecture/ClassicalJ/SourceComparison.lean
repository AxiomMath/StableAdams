module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.RankComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The source comparison of the localized topological row with `kuLocalRankPullback p`

Kitchloo, proof of Theorem 5.12 (`∇(BGL_(p)^{top}(ℂ))` is
`ku_(p)`), and the statement of Theorem 5.12.

The localized topological row has an isomorphism `localizedRowRankPullbackIso p analyticBaseVertex`
with `kuLocalRankPullback p`, compatible with the integral rank map
(`localizedRowRankPullbackIso_integral`).

* `markedSelectedIso`: the isomorphism `segalSelectedIso` of the fracture spectrum with
  `kuLocalRankPullback p` at the literal marks. It is `Classical.choose` of
  `segalSelectedRankComparison`, whose only recorded property is compatibility with the integral
  rank map;
* `classicalRowUnitIso`, `kuIsoLocalizedBGL`: the RF unit of the localized row and the resulting
  source comparison `kuLocalRankPullback p ≅ ∇(RF row)`, with `kuIsoLocalizedBGL_integral`, its
  compatibility with the integral rank map.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory MonoidalCategory Opposite
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

local notation "Bfrac" => StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj
  (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
local notation "Bcl" => StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex)
local notation "X" => singularLocalTwoSphere p

/-- The chosen comparison of the fracture spectrum with `kuLocalRankPullback p`, at the literal marks. -/
abbrev markedSelectedIso :
    Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}) :=
  segalSelectedIso p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id

/-- The RF unit of the localized row on zero-section spectra, inverted stably. -/
def classicalRowUnitIso :
    Ho.obj ((localizedRowZeroGraded p analyticBaseVertex).E.nabla : Spectrum.{1}) ≅
      Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (GammaSpace.nablaMap (RigSHom.zeroNat (show RigSHom (Bcl).X (RF.obj Bcl).X from ηR.app Bcl)))
    (RelativeCategoryHammocks.levelWeak_le_stableWeak
      (nabla_isLevelWeakEquivalence _ (zeroNat_level_weak_of_isEquiv (ηR.app Bcl) (isEquiv_ηR Bcl))))

/-- The source comparison of the localized row: the inverse of its comparison with the rank
pullback, followed by the Reedy unit. It is compatible with the integral rank map
(`kuIsoLocalizedBGL_integral`). -/
def kuIsoLocalizedBGL :
    Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1}) :=
  (localizedRowRankPullbackIso p analyticBaseVertex).symm ≪≫ classicalRowUnitIso p

theorem kuIsoLocalizedBGL_integral :
    (classicalRowUnitIso p).hom ≫ (kuIsoLocalizedBGL p).inv ≫ kuUnderlineToHZ p =
      Ho.map (StableAdams.ArithmeticFractureSquare.Coherent.zeroSpectrumIntegralRank (localizedRowZeroGraded p analyticBaseVertex)) := by
  change (classicalRowUnitIso p).hom ≫ ((classicalRowUnitIso p).inv ≫
    (localizedRowRankPullbackIso p analyticBaseVertex).hom) ≫ rankGammaHPullbackIntegral p = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact localizedRowRankPullbackIso_integral p analyticBaseVertex

end StableAdams.PLocalStableAdamsConjecture

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.DegreeZeroClassification
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
open private group_iso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- The actual inclusion into the derived Adams orbits is a bijection on components. -/
theorem kuOrbitInclMarked_zero_bijective :
    Function.Bijective (stableHomotopyGroupHoMap 0 (kuOrbitInclMarked p q hpq)) := by
  let e := markedSelectedIso p q hpq
  let ψ := fractureAdamsOperation p q
  let b := StableAdams.FreeSequentialSpectra.base (𝟙 _) (fractureAdamsOperation p q : Spectrum.Hom _ _)
  let k := derivedIso (adamsPair ψ) Ho
  have hb : Function.Bijective (stableHomotopyGroupMap b 0) :=
    segalOriginalCylinderBase_zero_bijective p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
      (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
      (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
      (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
      mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
      (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id
  change Function.Bijective (stableHomotopyGroupHoMap 0 (e.inv ≫ Ho.map b ≫ k.hom))
  erw [stableHomotopyGroupHoMap_comp 0 e.inv (Ho.map b ≫ k.hom), stableHomotopyGroupHoMap_comp 0 (Ho.map b) k.hom, stableHomotopyGroupHoMap_ofSpectrumMap 0 b]
  exact (((ConcreteCategory.isIso_iff_bijective _).mp (group_iso k 0)).comp hb).comp
    ((ConcreteCategory.isIso_iff_bijective _).mp (group_iso e.symm 0))

/-- The signed integral rank on components of the derived Adams orbits. -/
def placKuOrbitZeroRank :
    (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 0 ≃+ ℤ :=
  (AddEquiv.ofBijective (stableHomotopyGroupHoMap 0 (kuOrbitInclMarked p q hpq)).hom
    (kuOrbitInclMarked_zero_bijective p q hpq)).symm.trans (placKuIntegralRankEquiv p)

theorem placKuOrbitZeroRank_inclusion (x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 0) :
    placKuOrbitZeroRank p q hpq (stableHomotopyGroupHoMap 0 (kuOrbitInclMarked p q hpq) x) =
      placKuIntegralRankEquiv p x := by
  exact congrArg (placKuIntegralRankEquiv p) (AddEquiv.symm_apply_apply _ x)

end StableAdams.PLocalStableAdamsConjecture

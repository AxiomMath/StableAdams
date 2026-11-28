module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsOrbits
public import StableAdams.AlgebraicTopology.Picard.Even.PiZero
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.EvenPicardCoefficientMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.StableIntegralRank
import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.EvenPicardHalfRank
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorReduction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private theorem namedOrbit_rank_leg :
    kuOrbitInclMarked p q hpq ≫ homotopyOrbitJ p q hpq ≫ placIntegralRankViaMay p = kuUnderlineToHZ p := by
  let := placMayRoof_isIso p
  let e := markedSelectedIso p q hpq
  apply (cancel_epi e.hom).1
  change e.hom ≫ (e.inv ≫ homotopyOrbitInclusion (fractureAdamsOperation p q)) ≫ _ = _
  erw [← Category.assoc e.hom, Iso.hom_inv_id_assoc e, ← Category.assoc, homotopyOrbitJ_rawRestriction]
  simp only [placIntegralRankViaMay, Category.assoc, IsIso.hom_inv_id_assoc, stableMayClassifier_integralRank]
  exact (segalSelectedIso_integral p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
    (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id).symm

theorem homotopyOrbitJ_intrinsicRank (y : (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 0) :
    evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (homotopyOrbitJ p q hpq) y) =
      placKuOrbitZeroRank p q hpq y := by
  obtain ⟨x, rfl⟩ := (kuOrbitInclMarked_zero_bijective p q hpq).surjective y
  rw [placKuOrbitZeroRank_inclusion, ← evenStableIntegerRank_addEquiv_apply,
    ← placIntegralRankViaMayEquiv_eq_intrinsic, placIntegralRankViaMayEquiv_apply, placKuIntegralRankEquiv_apply]
  apply congrArg placLiftedHZRankEquiv
  have h := congrArg (stableHomotopyGroupHoMap 0) (namedOrbit_rank_leg p q hpq)
  rw [stableHomotopyGroupHoMap_comp 0 (kuOrbitInclMarked p q hpq) _, stableHomotopyGroupHoMap_comp 0 (homotopyOrbitJ p q hpq) _] at h
  exact ConcreteCategory.congr_hom h x

end StableAdams.PLocalStableAdamsConjecture

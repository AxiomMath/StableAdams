module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizationMap
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.HomologyTranslationSequence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneTranslation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.TranslationInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.TranslationCriterion
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiberHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.TranslationSurjective
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem sequence_map_inclusion
    (F : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ))
    {M : ModuleCat.{1} (ULift.{1} ℤ)} (ι : ∀ k, F.obj k ⟶ M) (a : M ⟶ M)
    (step : ∀ k, F.map (homOfLE (Nat.le_succ k)) ≫ ι (k+1) = ι k ≫ a)
    (k m : ℕ) (hkm : k ≤ m) (x : F.obj k) :
    (ι m).hom ((F.map (homOfLE hkm)).hom x) = (a.hom ^ (m-k)) ((ι k).hom x) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have factor : (homOfLE (Nat.le.step hkm) : k ⟶ m+1) =
        homOfLE hkm ≫ homOfLE (Nat.le_succ m) := Subsingleton.elim _ _
    have distance : m + 1 - k = (m - k) + 1 := by omega
    rw [factor, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, distance,
      pow_succ', Module.End.mul_apply, ← ih]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (step m)) _

variable (p : ℕ) [Fact p.Prime]

private abbrev sourceAction (n : ℕ) :=
  actH (ULift.{1} ℤ) (sphereMayOperatorBarGamma p) (sphereMayOperatorBarGamma_isSpecial p)
    (originalMayRankOneVertex p) n

private abbrev targetVertex := imageVertex (originalMayStrictEvenLeg p) (originalMayRankOneVertex p)

private abbrev targetAction (n : ℕ) :=
  actH (ULift.{1} ℤ) (strictEvenRankGamma p) (strictEvenRankGamma_isSpecial p) (targetVertex p) n

private abbrev sourceInclusion (n k : ℕ) :=
  SSet.homologyMap (originalMayUnaryFiberInclusion p k) liftedIntegerCoefficient n

private abbrev targetInclusion (n k : ℕ) :=
  SSet.homologyMap (strictEvenRankUnaryFiberInclusion p (ULift.up (Int.ofNat k)))
    liftedIntegerCoefficient n

/-- The actual rectified homology summands with their rank-one fold steps. -/
def originalMayRectifiedGradeHomologySeq (n : ℕ) : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
  Functor.ofSequence (fun k => originalMayGradeHomologyStep p k n)

/-- The target sequence uses the image of the actual source rank-one vertex. -/
abbrev originalMayStrictEvenGradeHomologySeq (n : ℕ) :=
  strictEvenRankTranslationSeq p (targetVertex p) (originalMayStrictEvenRankOne_image_grade p) n

theorem originalMayRectifiedGradeHomologySeq_map_inclusion (n k m : ℕ) (hkm : k ≤ m)
    (x : (originalMayRectifiedGradeHomologySeq p n).obj k) :
    (sourceInclusion p n m).hom (((originalMayRectifiedGradeHomologySeq p n).map
      (homOfLE hkm)).hom x) =
    ((sourceAction p n).hom ^ (m-k)) ((sourceInclusion p n k).hom x) := by
  apply sequence_map_inclusion (originalMayRectifiedGradeHomologySeq p n)
    (sourceInclusion p n) (sourceAction p n) _ k m hkm x
  intro j
  change (Functor.ofSequence (fun k => originalMayGradeHomologyStep p k n)).map
    (homOfLE (Nat.le_succ j)) ≫ sourceInclusion p n (j+1) = _
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact (originalMayGradeHomologyStep_inclusion p j n).symm

theorem originalMayStrictEvenGradeHomologySeq_map_inclusion (n k m : ℕ) (hkm : k ≤ m)
    (y : (originalMayStrictEvenGradeHomologySeq p n).obj k) :
    (targetInclusion p n m).hom (((originalMayStrictEvenGradeHomologySeq p n).map
      (homOfLE hkm)).hom y) =
    ((targetAction p n).hom ^ (m-k)) ((targetInclusion p n k).hom y) := by
  apply sequence_map_inclusion (originalMayStrictEvenGradeHomologySeq p n)
    (targetInclusion p n) (targetAction p n) _ k m hkm y
  intro j
  change (Functor.ofSequence (X := strictEvenRankNonnegativeHomology p n)
    (fun k => originalMayEvenTargetTranslation p (ULift.up (Int.ofNat k)) n)).map
      (homOfLE (Nat.le_succ j)) ≫ targetInclusion p n (j+1) = _
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact (originalMayEvenTargetTranslation_square p (ULift.up (Int.ofNat j)) n).symm

private abbrev stageMap (n k : ℕ) :=
  SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient n

/-- It suffices to hit translated classes from target half-rank zero and to
kill the kernel of each stage map after some source transition. -/
theorem rectifiedMayToEvenPicard_weak_of_eventual_grade_maps
    (hit : ∀ n (y : (originalMayStrictEvenGradeHomologySeq p n).obj 0),
      ∃ (m : ℕ) (x : (originalMayRectifiedGradeHomologySeq p n).obj m),
        ((originalMayStrictEvenGradeHomologySeq p n).map
          (homOfLE (Nat.zero_le m))).hom y = (stageMap p n m).hom x)
    (kill : ∀ n k (x : (originalMayRectifiedGradeHomologySeq p n).obj k),
      (stageMap p n k).hom x = 0 →
        ∃ (m : ℕ) (hkm : k ≤ m),
          ((originalMayRectifiedGradeHomologySeq p n).map (homOfLE hkm)).hom x = 0) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) := by
  apply rectifiedMayToEvenPicard_weak_of_strictEven_translation p
  · apply originalMay_translationSurjective_of_zeroFiber p
    intro n y
    obtain ⟨m, x, hx⟩ := hit n y
    refine ⟨m, (sourceInclusion p n m).hom x, ?_⟩
    have shift := originalMayStrictEvenGradeHomologySeq_map_inclusion p n 0 m (Nat.zero_le m) y
    have square := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (originalMayStrictEvenUnaryHomology_square p n m)) x
    simp only [Nat.sub_zero, hx] at shift
    exact shift.symm.trans square.symm
  · apply originalMayStrictEven_translationInjective_of_fibres p
    intro n k x hx
    obtain ⟨m, hkm, hm⟩ := kill n k x hx
    refine ⟨m-k, ?_⟩
    have shift := originalMayRectifiedGradeHomologySeq_map_inclusion p n k m hkm x
    rw [hm] at shift
    exact shift.symm.trans (sourceInclusion p n m).hom.map_zero

end StableAdams.EvenPicardSpectrum.MayRectification

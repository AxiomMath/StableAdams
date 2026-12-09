module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.EventualCriterion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.StabilizedComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeZero
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev literalGradeHomology (n : ℕ) :=
  mayZeroSectionGammaGradeSeq (singularLocalTwoSphere p) ⋙
    SSet.homologyFunctor liftedIntegerCoefficient n

/-- The checked augmentation isomorphisms intertwine all finite rank transitions. -/
def originalMayRectifiedToLiteralGradeHomologyIso (n : ℕ) :
    originalMayRectifiedGradeHomologySeq p n ≅ literalGradeHomology p n := by
  let f : originalMayRectifiedGradeHomologySeq p n ⟶ literalGradeHomology p n :=
    NatTrans.ofSequence (fun k => (originalMayGradeHomologyIso p k n).hom) fun k => by
      simp only [originalMayRectifiedGradeHomologySeq, literalGradeHomology, Functor.comp_map,
        mayZeroSectionGammaGradeSeq, Functor.ofSequence_map_homOfLE_succ, originalMayGradeHomologyStep]
      let e := originalMayGradeHomologyIso p (k + 1) n
      let step := SSet.homologyMap (mayZeroSectionGammaGradeTensorMap (singularLocalTwoSphere p) k)
        liftedIntegerCoefficient n
      change ((originalMayGradeHomologyIso p k n).hom ≫ step ≫ e.inv) ≫ e.hom =
        (originalMayGradeHomologyIso p k n).hom ≫ step
      simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  have h : ∀ k, IsIso (f.app k) := fun k => (originalMayGradeHomologyIso p k n).isIso_hom
  exact @asIso _ _ _ _ f (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ f h)

private abbrev rectifiedStageMap (n k : ℕ) :=
  SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient n

private theorem literalComparison_aug (n k : ℕ) (x : (originalMayRectifiedGradeHomologySeq p n).obj k) :
    (originalMayLiteralGradeComparison p n).app k
      ((originalMayRectifiedToLiteralGradeHomologyIso p n).hom.app k x) =
        (rectifiedStageMap p n k).hom x := by
  have cancel :
      (originalMayRectifiedToLiteralGradeHomologyIso p n).hom.app k ≫
        (originalMayLiteralGradeComparison p n).app k = rectifiedStageMap p n k := by
    rw [originalMayLiteralGradeComparison_app]
    change (originalMayGradeHomologyIso p k n).hom ≫
      (originalMayGradeHomologyIso p k n).inv ≫ rectifiedStageMap p n k = _
    rw [Iso.hom_inv_id_assoc]
  exact ConcreteCategory.congr_hom cancel x

/-- Eventual comparison on the literal grades implies recognition of the actual
May right leg. -/
theorem rectifiedMayToEvenPicard_weak_of_literalGradeEventual
    (eventual : ∀ n, gradeHomologyEventual (originalMayLiteralGradeComparison p n)) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) := by
  apply rectifiedMayToEvenPicard_weak_of_eventual_grade_maps p
  · intro n y
    obtain ⟨m, _, x, hx⟩ := (eventual n).1 0 y
    let e := originalMayRectifiedToLiteralGradeHomologyIso p n
    have onto := ((ConcreteCategory.isIso_iff_bijective _).1 (e.app m).isIso_hom).2
    obtain ⟨x', he⟩ := onto x
    exact ⟨m, x', (hx.trans (congrArg ((originalMayLiteralGradeComparison p n).app m) he.symm)).trans
      (literalComparison_aug p n m x')⟩
  · intro n k x hx
    let e := originalMayRectifiedToLiteralGradeHomologyIso p n
    let f := originalMayLiteralGradeComparison p n
    have eq : f.app k (e.hom.app k x) = f.app k 0 :=
      (literalComparison_aug p n k x).trans (hx.trans (f.app k).hom.map_zero.symm)
    obtain ⟨m, hkm, hm⟩ := (eventual n).2 k (e.hom.app k x) 0 eq
    refine ⟨m, hkm, ?_⟩
    have into := ((ConcreteCategory.isIso_iff_bijective _).1 (e.app m).isIso_hom).1
    apply into
    exact (ConcreteCategory.congr_hom (e.hom.naturality (homOfLE hkm)) x).trans
      (hm.trans (((literalGradeHomology p n).map (homOfLE hkm)).hom.map_zero.trans
        (e.hom.app m).hom.map_zero.symm))

/-- The actual stabilized grade homology map is the remaining recognition test. -/
theorem rectifiedMayToEvenPicard_weak_of_stabilizedGradeHomology
    (bijective : ∀ n, Function.Bijective (originalMayStabilizedGradeHomology p n)) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  rectifiedMayToEvenPicard_weak_of_literalGradeEventual p
    fun n => (originalMay_gradeEventual_iff_bijective p n).2 (bijective n)

/-- Recognition requires the comparison in positive degrees. Degree zero
follows from the component calculation for the actual May leg. -/
theorem rectifiedMayToEvenPicard_weak_of_positiveGradeHomology
    (bijective : ∀ n, Function.Bijective (originalMayStabilizedGradeHomology p (n+1))) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  rectifiedMayToEvenPicard_weak_of_stabilizedGradeHomology p
    (Nat.casesOn · (originalMayStabilizedGradeHomology_zero_bijective p) bijective)

end StableAdams.EvenPicardSpectrum.MayRectification

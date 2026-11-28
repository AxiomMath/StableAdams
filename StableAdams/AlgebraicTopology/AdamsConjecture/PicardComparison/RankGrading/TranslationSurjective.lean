module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.StableEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Special
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedSpecial
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneTranslation
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.DirectSum
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.CoproductCofan
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.FoldAction
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev A := sphereMayOperatorBarGamma p
private abbrev B := strictEvenRankGamma p
private abbrev φ := originalMayStrictEvenLeg p
private abbrev v := originalMayRankOneVertex p
private abbrev b (q : ℕ) := (actH (ULift.{1} ℤ) (B p) (strictEvenRankGamma_isSpecial p)
  (imageVertex (φ p) (v p)) q).hom
private abbrev u (q : ℕ) := (SSet.homologyMap (originalMayStrictEvenUnary p) liftedIntegerCoefficient q).hom
private abbrev incl (z : ULift.{1} ℤ) (q : ℕ) :=
  SSet.homologyMap (strictEvenRankUnaryFiberInclusion p z) liftedIntegerCoefficient q

/-- It suffices to hit the zero half-rank fibre after translation. All integer half-ranks
follow from the actual fibre translation squares and their invertible top edges. -/
theorem originalMay_translationSurjective_of_zeroFiber
    (hzero : ∀ q (y : ↥(SSet.homology (strictEvenRankUnaryFiber p 0) liftedIntegerCoefficient q)),
      ∃ (j : ℕ), ∃ x, (b p q ^ j) (incl p 0 q y) = u p q x) :
    translationSurjective (strictEvenRankGamma_isSpecial p) (φ p) (v p) := by
  intro q y
  let a := (actH (ULift.{1} ℤ) (A p) (sphereMayOperatorBarGamma_isSpecial p) (v p) q).hom
  have hc : u p q ∘ₗ a = b p q ∘ₗ u p q :=
    actH_comm (sphereMayOperatorBarGamma_isSpecial p) (strictEvenRankGamma_isSpecial p) (φ p) (v p) q
  let H := TranslationGlue.eventuallyHit a (b p q) (u p q) hc
  have shift (z) : b p q z ∈ H ↔ z ∈ H := by
    constructor
    · rintro ⟨j, x, hx⟩
      exact ⟨j+1, x, by simpa only [pow_succ, Module.End.mul_apply] using hx⟩
    · rintro ⟨j, x, hx⟩
      refine ⟨j, a x, ?_⟩
      calc
        (b p q ^ j) (b p q z) = b p q ((b p q ^ j) z) := by
          rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
        _ = u p q (a x) := (congrArg (b p q) hx).trans (LinearMap.congr_fun hc x).symm
  let P (z : ℤ) := ∀ x, incl p (ULift.up z) q x ∈ H
  have next (z : ℤ) : P z ↔ P (z+1) := by
    let t := originalMayEvenTargetTranslation p (ULift.up z) q
    have sq (x) : b p q (incl p (ULift.up z) q x) = incl p (ULift.up (z+1)) q (t x) :=
      ConcreteCategory.congr_hom (originalMayEvenTargetTranslation_square p (ULift.up z) q) x
    constructor
    · intro h x'
      obtain ⟨x, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective t).1
        (originalMayEvenTargetTranslation_isIso p (ULift.up z) q)).surjective x'
      exact sq x ▸ (shift _).2 (h x)
    · intro h x
      exact (shift _).1 ((sq x).symm ▸ h (t x))
  have allRanks (z : ℤ) : P z := by
    induction z using Int.induction_on with
    | zero => exact hzero q
    | succ k ih => exact (next _).1 ih
    | pred k ih => exact (next _).2 (by simpa using ih)
  let family := fun z => incl p z q
  obtain ⟨w, rfl⟩ := (TranslationGlue.cofan_toModule_bijective.{1,0,1} family
    (strictEvenRankUnaryHomology_isColimit p q)).surjective y
  change DirectSum.toModule _ _ _ (fun z => (family z).hom) w ∈ H
  induction w using DirectSum.induction_on with
  | zero => simpa only [map_zero] using H.zero_mem
  | of i x =>
    rw [← DirectSum.lof_eq_of (ULift.{1} ℤ), DirectSum.toModule_lof]
    exact allRanks i.down x
  | add x y hx hy => simpa only [map_add] using H.add_mem hx hy

end StableAdams.EvenPicardSpectrum.MayRectification

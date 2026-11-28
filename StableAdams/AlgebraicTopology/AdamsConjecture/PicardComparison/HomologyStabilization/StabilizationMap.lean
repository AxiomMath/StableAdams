module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.RankAugmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedSpecial
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev C := liftedIntegerCoefficient

/-- Grade-wise homology comparison with the literal label fibre. -/
def originalMayGradeHomologyIso (k q : ℕ) :
    (originalMayUnaryFiber p k).homology C q ≅
      (mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade k)).homology C q := by
  let f := originalMayGradeAugmentation p k
  let := isIso_homologyMap_of_weak (ULift.{1} ℤ) f (originalMayGradeAugmentation_weak p k) q
  exact asIso (SSet.homologyMap f C q)

/-- Translation between homology summands of the original, rectified source. -/
def originalMayGradeHomologyStep (k q : ℕ) :
    (originalMayUnaryFiber p k).homology C q ⟶ (originalMayUnaryFiber p (k+1)).homology C q :=
  (originalMayGradeHomologyIso p k q).hom ≫
    SSet.homologyMap (mayZeroSectionGammaGradeTensorMap (X p) k) C q ≫
    (originalMayGradeHomologyIso p (k+1) q).inv

private theorem transfer {V : Type*} [Category* V] {M N A B A' B' : V}
    (e : A ≅ A') (d : B ≅ B') (t : A' ⟶ B') (i : A ⟶ M) (j : B ⟶ M)
    (i' : A' ⟶ N) (j' : B' ⟶ N) (u : M ⟶ N) [Mono u] (a : M ⟶ M) (b : N ⟶ N)
    (hi : e.hom ≫ i' = i ≫ u) (hj : d.hom ≫ j' = j ≫ u)
    (hs : i' ≫ b = t ≫ j') (ha : a ≫ u = u ≫ b) :
    i ≫ a = (e.hom ≫ t ≫ d.inv) ≫ j := by
  apply (cancel_mono u).mp
  simp only [Category.assoc, ha, ← hj, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← hi, Category.assoc, hs]

private theorem gradeIso_incl (k q : ℕ) :
    (originalMayGradeHomologyIso p k q).hom ≫ SSet.homologyMap (mayZeroSectionGammaGradeInclusion (X p) (unaryNatGrade k)) C q =
      SSet.homologyMap (originalMayUnaryFiberInclusion p k) C q ≫ SSet.homologyMap (originalMayUnaryAugmentation p) C q :=
  (SSet.homologyMap_comp _ _ _ _ _ C q).symm.trans
    ((congrArg (fun f => SSet.homologyMap f C q) (originalMayGradeAugmentation_inclusion p k)).trans
      (SSet.homologyMap_comp _ _ _ _ _ C q))

theorem originalMayGradeHomologyStep_inclusion (k q : ℕ) :
    SSet.homologyMap (originalMayUnaryFiberInclusion p k) C q ≫ actH (ULift.{1} ℤ)
      (sphereMayOperatorBarGamma p) (sphereMayOperatorBarGamma_isSpecial p) (originalMayRankOneVertex p) q =
    originalMayGradeHomologyStep p k q ≫ SSet.homologyMap (originalMayUnaryFiberInclusion p (k+1)) C q := by
  let u := SSet.homologyMap (originalMayUnaryAugmentation p) C q
  let := isIso_homologyMap_of_weak (ULift.{1} ℤ) (originalMayUnaryAugmentation p) (originalMayUnaryAugmentation_weak p) q
  apply transfer (originalMayGradeHomologyIso p k q) (originalMayGradeHomologyIso p (k+1) q) _ _ _ _ _ u _ _
    (gradeIso_incl p k q) (gradeIso_incl p (k+1) q) (mayZeroSectionGammaGradeTensor_homology_square (X p) k q)
  have h := actH_natural (ULift.{1} ℤ) (sphereMayOperatorBarGamma_isSpecial p) (mayZeroSectionGamma_isSpecial (X p))
    (mayOperatorBarAugmentation (X p)) (originalMayRankOneVertex p) q
  change _ = u ≫ actH _ _ _ ((originalMayUnaryAugmentation p).app _ (originalMayRankOneVertex p)) q at h
  rw [originalMayRankOneVertex_aug] at h
  exact h

end StableAdams.EvenPicardSpectrum.MayRectification

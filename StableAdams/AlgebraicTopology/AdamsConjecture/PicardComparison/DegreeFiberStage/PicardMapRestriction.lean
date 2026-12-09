module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.RankComponent
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p
private abbrev q := mayOperatorBarFirstProjection (X p)
private abbrev laws := originalMayStrictLaws p
private abbrev P := presentation p
private abbrev M := monoidalPresentation p
private abbrev includeCore := InvertibleFiberCore.originalInclusion (P p) (M p)

omit [Fact p.Prime] in
theorem originalPicardRetainedToCore_toPresentation :
    originalPicardRetainedToCore p ≫ includeCore p =
      (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
        InvertiblePresentation.inclusion (P p) (M p) := by
  let e := ComponentSegal.fibreIso (picardCoreProjection p) 1
  let i := (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι
  let j := InvertiblePresentation.inclusion (P p) (M p)
  let U := InvertibleFiberCore.unitFibreIso (P p) (M p)
  change (e.inv ≫ U.hom) ≫ includeCore p = i ≫ j
  rw [Category.assoc, InvertibleFiberCore.unitFibreIso_inclusion]
  have h := ComponentSegal.fibreIso_ι (picardCoreProjection p) 1
  exact (congrArg (e.inv ≫ ·) ((congrArg (· ≫ j) h).symm.trans (Category.assoc e.hom i j))).trans
    (e.inv_hom_id_assoc (i ≫ j))

/-- Before restricting the grade, the actual original-core map represents
the localized native May spectrum-over-base map. -/
theorem originalMaySubdivisionToCore_ambient :
    originalMaySubdivisionToCore p ≫ includeCore p =
      nativeMaySubdivisionFibre (X p) 1 ≫
        (CommaRect.Eb (q p) (CoCart.pt 1)).ι ≫ (mayOperatorBarSpectrumOverBase (X p) p (laws p)).left := by
  unfold originalMaySubdivisionToCore
  simp only [Category.assoc, originalPicardRetainedToCore_toPresentation, originalMayRightLeg_fibreFamily_ambient]

variable (k : ℕ)

private abbrev degree : ℤ := 2 * (k : ℤ)

private def forgetGrade : nativeMaySubdivisionGrade p k ⟶ nativeMayLabelSubdivision (X p) 1 :=
  SSet.Subcomplex.ι _

/-- The original May chain underlying the rank-`k` subdivided label. -/
def originalMaySubdivisionGradeChain :
    nativeMaySubdivisionGrade p k ⟶ nerve (simplexCategoryOf (mayOperatorBar (X p))) :=
  forgetGrade p k ≫ nativeMaySubdivisionFibre (X p) 1 ≫ (CommaRect.Eb (q p) (CoCart.pt 1)).ι

theorem originalMaySubdivisionGradeChain_over :
    originalMaySubdivisionGradeChain p k ≫ q p = SSet.const (CommaRect.bv (CoCart.pt 1)) := by
  unfold originalMaySubdivisionGradeChain
  simp only [Category.assoc, ContrFiber.fib_ι_q, SSet.comp_const]

theorem originalMaySubdivisionGradeChain_constantTag (n : ℕ)
    (s : (nativeMaySubdivisionGrade p k) _⦋n⦌) :
    ((originalMaySubdivisionGradeChain p k).app (op ⦋n⦌) s) ⋙
        firstTag (mayOperatorBarTag (X p)) = (Functor.const _).obj (CoCart.pt 1) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (originalMaySubdivisionGradeChain_over p k) (op ⦋n⦌)) s
  exact h.trans (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    change 𝟙 (CoCart.pt 1) = 𝟙 _ ≫ 𝟙 _
    exact (Category.comp_id _).symm))

/-- The exact rank stage, included in the ambient localized presentation,
is the original native May map evaluated on that rank's chains. -/
theorem originalMaySubdivisionCoreStage_ambient :
    originalMaySubdivisionCoreStage p k ≫ originalPicardCoreDegreeFiberInclusion p (degree k) ≫
      includeCore p =
        originalMaySubdivisionGradeChain p k ≫ (mayOperatorBarSpectrumOverBase (X p) p (laws p)).left := by
  rw [originalMaySubdivisionCoreStage_toCore_assoc, originalMaySubdivisionToCore_ambient]
  unfold originalMaySubdivisionGradeChain
  simp only [Category.assoc]
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification

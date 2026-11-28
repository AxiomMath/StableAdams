module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.NatGrade
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeDecomposition
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Partition
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.PartitionWeakEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.OpTot StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev G := (BGX (X p)).G
private abbrev label := PtSSet.toSSet.mapIso
  ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso (mayZeroSectionLabelIso (X p)))
private abbrev aug := originalMayUnaryAugmentation p ≫ (label p).hom
private abbrev labelUnary := (G p).E.level 1

private def srcParts : Partition (originalMayUnary p) (ULift.{1} (Vec 1)) where
  P i := { obj := fun K => {s | originalMayUnaryGrade p K s = unaryNatGrade.symm i}
           map := fun f s h => (originalMayUnaryGrade_map p f s).trans h }
  cover K s := ⟨unaryNatGrade (originalMayUnaryGrade p K s), rfl⟩
  disj _ _ _ _ hi hj := unaryNatGrade.symm.injective (hi.symm.trans hj)

private def tgtParts : Partition (labelUnary p) (ULift.{1} (Vec 1)) where
  P i := { obj := fun K => {s | (G p).grade 1 K s = i.down}
           map := fun f s h => ((G p).grade_map 1 f s).trans h }
  cover K s := ⟨⟨(G p).grade 1 K s⟩, rfl⟩
  disj _ _ _ _ hi hj := ULift.ext (hi.symm.trans hj)

private theorem aug_mem (i : ULift.{1} (Vec 1)) (K : SimplexCategoryᵒᵖ) (s : (originalMayUnary p).obj K)
    (hs : s ∈ ((srcParts p).P i).obj K) : (aug p).app K s ∈ ((tgtParts p).P i).obj K := by
  change (G p).grade 1 K ((aug p).app K s) = i.down
  exact congrArg ULift.down (unaryNatGrade.symm.injective
    (a₁ := ⟨(G p).grade 1 K ((aug p).app K s)⟩) (a₂ := i) hs)

/-- The actual unary augmentation in grade k, followed by the literal label chart. -/
def originalMayGradeAugmentation (k : ℕ) :
    originalMayUnaryFiber p k ⟶ mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade k) :=
  restrict (srcParts p) (tgtParts p) (aug p) (aug_mem p) (unaryNatGrade k)

theorem originalMayGradeAugmentation_weak (k : ℕ) :
    SSetW.IsWeakEquivalence (originalMayGradeAugmentation p k) :=
  gradedPullback_weak (srcParts p) (tgtParts p) (aug p) (aug_mem p)
    ((originalMayUnaryAugmentation_weak p).comp (SSetW.isWeakEquivalence_of_isIso (label p).hom))
    (unaryNatGrade k) rfl

private theorem chartOnFibre (Y : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{1}) (i : ULift.{1} (Vec 1)) :
    let l := PtSSet.toSSet.mapIso ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso (mayZeroSectionLabelIso Y))
    let j : mayZeroSectionGammaGradeFamily Y i ⟶ (BGX Y).G.E.level 1 :=
      {app := fun _ => TypeCat.ofHom Subtype.val, naturality := fun _ _ _ => rfl}
    mayZeroSectionGammaGradeInclusion Y i = j ≫ l.inv := rfl

private theorem cancelChart {A B C D E : SSet.{1}} (g : A ⟶ B) (j : B ⟶ C)
    (e : D ≅ C) (i : A ⟶ E) (f : E ⟶ D) (h : g ≫ j = (i ≫ f) ≫ e.hom)
    (v : B ⟶ D) (hv : v = j ≫ e.inv) :
    g ≫ v = i ≫ f := by rw [hv, ← Category.assoc, h, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem restrictInclusion {A B : SSet.{1}} {I : Type 1} (P : Partition A I)
    (Q : Partition B I) (f : A ⟶ B) (h : ∀ i K s, s ∈ (P.P i).obj K → f.app K s ∈ (Q.P i).obj K)
    (i : I) : restrict P Q f h i ≫ (Q.P i).ι = (P.P i).ι ≫ f := rfl

private theorem augSquare (k : ℕ) :
    originalMayGradeAugmentation p k ≫ (((tgtParts p).P (unaryNatGrade k)).ι) =
      (originalMayUnaryFiberInclusion p k ≫ originalMayUnaryAugmentation p) ≫ (label p).hom :=
  (restrictInclusion (srcParts p) (tgtParts p) (aug p) (aug_mem p) (unaryNatGrade k)).trans
    (Category.assoc (originalMayUnaryFiberInclusion p k) (originalMayUnaryAugmentation p) (label p).hom).symm

theorem originalMayGradeAugmentation_inclusion (k : ℕ) :
    originalMayGradeAugmentation p k ≫ mayZeroSectionGammaGradeInclusion (X p) (unaryNatGrade k) =
      originalMayUnaryFiberInclusion p k ≫ originalMayUnaryAugmentation p :=
  cancelChart (originalMayGradeAugmentation p k) (((tgtParts p).P (unaryNatGrade k)).ι)
    (label p) (originalMayUnaryFiberInclusion p k) (originalMayUnaryAugmentation p) (augSquare p k)
    (mayZeroSectionGammaGradeInclusion (X p) (unaryNatGrade k)) (chartOnFibre (X p) (unaryNatGrade k))

end StableAdams.EvenPicardSpectrum.MayRectification

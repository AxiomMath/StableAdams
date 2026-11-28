module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.InversePairGrade
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.RankAugmentation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev G := (BGX (X p)).G
private abbrev n := FinPt.of 1
private abbrev u := evalU n
private abbrev W := u.map (forgetLabelPairs (X p))
private abbrev L := u.mapIso (mayZeroSectionLabelIso (X p))
private abbrev aug := augmentationOfSpan (inversePairLabelMay (X p)) (mayOperatorBarFirstProjection (X p))
  (mayOperatorBarFirstOver (X p) ≫ operatorBarToTotal (inversePairLabelMay (X p)))
private abbrev first := firstVertexMap ((rectifiedTotalDiagram (inversePairLabelMay (X p))).obj (CoCart.pt 1))

private def toLiteral (k : ℕ) : inversePairMayGrade p k ⟶ mayZeroSectionGammaGradeFamily (X p) (unaryNatGrade k) where
  app K := TypeCat.ofHom fun s => ⟨(W p).app K s.val, by
    apply congrArg ULift.down
    apply unaryNatGrade.symm.injective (a₁ := ⟨_⟩) (a₂ := unaryNatGrade k)
    exact (congrArg (fun v : Vec 1 => v.val 1) ((gradedW (selfEqDiscreteFixedSmash (X p))).grade_f 1 K s.val)).trans s.property⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (NatTrans.naturality_apply (W p) g s.val)

private theorem augmentation_chart :
    u.map (mayOperatorBarAugmentation (X p)) ≫ (L p).hom = u.map (aug p) ≫ W p := by
  change u.map _ ≫ u.map _ = u.map _ ≫ u.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg u.map
  unfold mayOperatorBarAugmentation
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem chart_square (k : ℕ) :
    inversePairMayGradeSubdivision p k ≫ toLiteral p k =
      nativeMaySubdivisionGradeInclude p k ≫ originalMayGradeAugmentation p k := by
  ext K s
  apply Subtype.ext
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (nativeMaySubdivisionAugmentation (X p) 1) K) s.val
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (augmentation_chart p) K)
    ((nativeMaySubdivisionInclude (X p) 1).app K s.val)
  exact (congrArg (fun z => (W p).app K z) he).symm.trans hc.symm

def inversePairGradeToRankMonoidBar (k : ℕ) :=
  toLiteral p k ≫ (mayZeroSectionGammaRankMonoidBarIso (X p) k).inv

private theorem iso_retract {A B C : SSet.{1}} (f : C ⟶ B) (e : A ≅ B) (K : SimplexCategoryᵒᵖ)
    (s : A.obj K) (y : C.obj K) (h : f.app K y = e.hom.app K s) : (f ≫ e.inv).app K y = s :=
  (congrArg (fun z => e.inv.app K z) h).trans (ConcreteCategory.congr_hom (Iso.hom_inv_id_app e K) s)

theorem inversePairGradeToRankMonoidBar_eq_of_forget (k : ℕ) (K : SimplexCategoryᵒᵖ)
    (y : (inversePairMayGrade p k).obj K) (s : (selfEqRankMonoidAction (X p) k).actionCat.singNerve.obj K)
    (h : (W p).app K y.val = ((mayZeroSectionGammaRankMonoidBarIso (X p) k).hom.app K s).val) :
    (inversePairGradeToRankMonoidBar p k).app K y = s :=
  iso_retract (toLiteral p k) (mayZeroSectionGammaRankMonoidBarIso (X p) k) K s y (Subtype.ext h)

theorem inversePairGradeToRankMonoidBar_weak (k : ℕ) : SSetW.IsWeakEquivalence (inversePairGradeToRankMonoidBar p k) :=
  (SSetW.IsWeakEquivalence.of_comp_right (inversePairMayGradeSubdivision_weak p k)
    ((chart_square p k).symm ▸ (nativeMaySubdivisionGradeInclude_weak p k).comp
      (originalMayGradeAugmentation_weak p k))).comp (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.EvenPicardSpectrum.MayRectification

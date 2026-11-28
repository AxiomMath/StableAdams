module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.Grade
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.Augmentation
import StableAdams.AlgebraicTopology.GammaSpace.Permutative.ComponentRank
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.OpTot StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.RigidReedyU

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev G := mayGradedE (selfEqDiscreteFixedSmash (X p))
private abbrev n := FinPt.of 1
private abbrev u := evalU n
private abbrev aug := augmentationOfSpan (inversePairLabelMay (X p)) (mayOperatorBarFirstProjection (X p))
  (mayOperatorBarFirstOver (X p) ≫ operatorBarToTotal (inversePairLabelMay (X p)))
private abbrev first := firstVertexMap ((rectifiedTotalDiagram (inversePairLabelMay (X p))).obj (CoCart.pt 1))

private theorem aug_rank :
    mayOperatorBarAugmentation (X p) ≫ mayZeroSectionGammaRankHom (X p) =
      aug p ≫ forgetLabelPairs (X p) ≫ gradeHom (BGX (X p)).G := by
  unfold mayOperatorBarAugmentation mayZeroSectionGammaRankHom
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem nativeMaySubdivisionIntrinsicRank (K : SimplexCategoryᵒᵖ)
    (s : (nativeMayLabelSubdivision (X p) 1).obj K) :
    originalMayUnaryGrade p K ((nativeMaySubdivisionInclude (X p) 1).app K s) =
      ((G p).grade 1 K ((first p).app K s)).val 1 := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app
    (nativeMaySubdivisionAugmentation (X p) 1) K) s
  have hr := congrArg (fun t : sphereMayOperatorBarGamma p ⟶ natU => ((u.map t).app K ((nativeMaySubdivisionInclude (X p) 1).app K s)).val 1)
    (aug_rank p)
  exact (congrArg ULift.down hr).trans ((congrArg (fun v : Vec 1 => v.val 1)
    ((gradedW (selfEqDiscreteFixedSmash (X p))).grade_f 1 K _)).trans
      (congrArg (fun z => ((G p).grade 1 K z).val 1) he))

private def rankParts (T : GradedGamma.{1}) : Partition (T.E.level 1) (ULift.{1} ℕ) where
  P k := { obj := fun K => {s | (T.grade 1 K s).val 1 = k.down}
           map := fun g _ h => (congrArg (fun v : Vec 1 => v.val 1) (T.grade_map 1 g _)).trans h }
  cover K s := ⟨⟨(T.grade 1 K s).val 1⟩, rfl⟩
  disj _ _ _ _ hi hj := ULift.ext (hi.symm.trans hj)

private def pulledRanks : Partition (nativeMayLabelSubdivision (X p) 1) (ULift.{1} ℕ) where
  P k := ((rankParts (G p)).P k).preimage (first p)
  cover K s := (rankParts (G p)).cover K ((first p).app K s)
  disj K s i j hi hj := (rankParts (G p)).disj K ((first p).app K s) i j hi hj

abbrev inversePairMayGrade (k : ℕ) := ((rankParts (G p)).P (ULift.up k)).toSSet

private def chartIso {T : SSet.{1}} (P Q : T.Subcomplex)
    (h : ∀ K s, s ∈ P.obj K ↔ s ∈ Q.obj K) : P.toSSet ≅ Q.toSSet where
  hom := {app := fun K => TypeCat.ofHom fun s => ⟨s.val, (h K s.val).1 s.property⟩,
          naturality := fun _ _ _ => rfl}
  inv := {app := fun K => TypeCat.ofHom fun s => ⟨s.val, (h K s.val).2 s.property⟩,
          naturality := fun _ _ _ => rfl}
  hom_inv_id := rfl
  inv_hom_id := rfl

private def originalRank (k : ℕ) : (originalMayUnary p).Subcomplex where
  obj K := {s | originalMayUnaryGrade p K s = k}
  map g _ h := (originalMayUnaryGrade_map p g _).trans h

private abbrev sourceRank (k : ℕ) :=
  (originalRank p k).preimage (nativeMaySubdivisionInclude (X p) 1)

private def gradeIso (k : ℕ) : nativeMaySubdivisionGrade p k ≅
    ((pulledRanks p).P (ULift.up k)).toSSet :=
  chartIso (sourceRank p k) ((pulledRanks p).P (ULift.up k))
    (fun K s => by
      change originalMayUnaryGrade p K _ = k ↔ ((G p).grade 1 K ((first p).app K s)).val 1 = k
      rw [nativeMaySubdivisionIntrinsicRank])

def inversePairMayGradeSubdivision (k : ℕ) : nativeMaySubdivisionGrade p k ⟶ inversePairMayGrade p k :=
  (gradeIso p k).hom ≫ restrict (pulledRanks p) (rankParts (G p)) (first p) (fun _ _ _ h => h) (ULift.up k)

theorem inversePairMayGradeSubdivision_weak (k : ℕ) : SSetW.IsWeakEquivalence (inversePairMayGradeSubdivision p k) :=
  (SSetW.isWeakEquivalence_of_isIso (gradeIso p k).hom).comp
    (restrict_weak (pulledRanks p) (rankParts (G p)) (first p) (fun _ _ _ h => h)
      (firstVertexMap_weak _) (ULift.up k))

private abbrev W := u.map (forgetLabelPairs (X p))

end StableAdams.EvenPicardSpectrum.MayRectification

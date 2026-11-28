module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CorrectedPushforward
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateReindex
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.PointFormula
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

def sectionPoint (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) (U : RS m)
    (x : Fobj (factors X I) U) (t : {t : Fin (m + 1) // t ≠ 0}) : RV X (I.val t.val) :=
  GradeTree.rankCast X (congrArg I.val (Fin.succ_pred t.val t.property))
    (if ht : (t.val.pred t.property).succ ∈ U.carrier then
      coord (factors X I) x ⟨t.val.pred t.property, ht⟩
    else rpt X (I.val (t.val.pred t.property).succ))

theorem sectionPoint_succ (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) (U : RS m)
    (x : Fobj (factors X I) U) (i : Fin m) (hi : i.succ ∈ U.carrier) :
    sectionPoint X I U x ⟨i.succ, Fin.succ_ne_zero i⟩ = coord (factors X I) x ⟨i, hi⟩ := by
  simp only [sectionPoint, Fin.pred_succ, dite_eq_left hi]
  rfl

def actualMayA (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (S : RS n) (v : Fobj (factors X I) (sourceSupport d S)) :
    Fobj (factors X (MonoidGamma.push d I)) S :=
  fun s ↦ (coordinateObject (selfEqFixedSmash X) (mayGrade I)
    (mayGrade (MonoidGamma.push d I)) d.toFun rfl
    (sectionPoint X I (sourceSupport d S) v, h)).1
      ⟨s.val.succ, Fin.succ_ne_zero s.val⟩

theorem actualMayA_eq_quotient_correction (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (S : RS n) (v : Fobj (factors X I) (sourceSupport d S)) :
    actualMayA X d I h S v = actualA X d I h S v := by
  funext s
  rw [actualMayA, actual_point_formula]
  change sv (outputUnit X d I s.val h).val
    (GradeTree.rankCast X _
      (blockQuotient d.toFun I.val s.val.succ d.map_zero (Fin.succ_ne_zero s.val) X
        (blockTuple X d.toFun I.val s.val.succ (sectionPoint X I (sourceSupport d S) v)))) =
    sv (outputUnit X d I s.val h).val
      (GradeTree.rankCast X _
        (blockQuotient d.toFun I.val s.val.succ d.map_zero (Fin.succ_ne_zero s.val) X
          (fun j ↦ coord (factors X I) v (blockSourceIndex d S s j))))
  apply congrArg (sv (outputUnit X d I s.val h).val)
  apply congrArg (GradeTree.rankCast X _)
  apply congrArg (blockQuotient d.toFun I.val s.val.succ d.map_zero
    (Fin.succ_ne_zero s.val) X)
  funext j
  exact sectionPoint_succ X I (sourceSupport d S) v j.val
    (blockSourceIndex d S s j).property

theorem correctedPE_actualMayA (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (p : PE (factors X I) (sections A.X m I)) (S : RS n)
    (v : Fobj (factors X I) (sourceSupport d S)) :
    (nat (PtoNE _ _ (correctedPE A X hA d I h p))).val S
        (actualMayA X d I h S v) =
      structural A.X d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat (PtoNE _ _ p)).val (sourceSupport d S) v) := by
  rw [actualMayA_eq_quotient_correction]
  exact correctedPE_actualA A X hA d I h p S v

end StableAdams.PrincipalizationUnitCorrection

module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.PointCocycle
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.SectionPoint
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.PointFormula
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.MaySectionCocycle

def gradedObject {m : ℕ} (I : Vec m) : GrPt := ⟨m, mayGrade I⟩

def gradedMap {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    gradedObject I ⟶ gradedObject (MonoidGamma.push d I) :=
  ⟨d.toFun, d.map_zero, rfl⟩

def restrictPoint (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) (S : RS m)
    (v : ∀ t : {t : Fin (m + 1) // t ≠ 0}, RV X (I.val t)) :
    Fobj (factors X I) S :=
  fun s ↦ v ⟨s.val.succ, Fin.succ_ne_zero s.val⟩

theorem restrictPoint_sectionPoint (X : SmashPow.PtSSet.{u}) {m : ℕ}
    (I : Vec m) (S : RS m) (v : Fobj (factors X I) S) :
    restrictPoint X I S (sectionPoint X I S v) = v := by
  funext s
  exact sectionPoint_succ X I S v s.val s.property

theorem actualMayA_restrict (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS n)
    (v : ∀ t : {t : Fin (m + 1) // t ≠ 0}, RV X (I.val t)) :
    actualMayA X d I h S (restrictPoint X I (sourceSupport d S) v) =
      restrictPoint X (MonoidGamma.push d I) S
        (pointA (selfEqFixedSmash X) (gradedMap d I) v h) := by
  funext s
  change (coordinateObject (selfEqFixedSmash X) (mayGrade I)
      (mayGrade (MonoidGamma.push d I)) d.toFun rfl
      (sectionPoint X I (sourceSupport d S)
        (restrictPoint X I (sourceSupport d S) v), h)).1
      ⟨s.val.succ, Fin.succ_ne_zero s.val⟩ =
    (coordinateObject (selfEqFixedSmash X) (mayGrade I)
      (mayGrade (MonoidGamma.push d I)) d.toFun rfl (v, h)).1
      ⟨s.val.succ, Fin.succ_ne_zero s.val⟩
  rw [actual_point_formula, actual_point_formula]
  apply congrArg (sv (outputUnit X d I s.val h).val)
  apply congrArg (GradeTree.rankCast X _)
  apply congrArg (blockQuotient d.toFun I.val s.val.succ d.map_zero
    (Fin.succ_ne_zero s.val) X)
  funext j
  change sectionPoint X I (sourceSupport d S)
      (restrictPoint X I (sourceSupport d S) v) ⟨j.val.succ, Fin.succ_ne_zero j.val⟩ =
    v ⟨j.val.succ, Fin.succ_ne_zero j.val⟩
  exact sectionPoint_succ X I (sourceSupport d S)
    (restrictPoint X I (sourceSupport d S) v) j.val
    (blockSourceIndex d S s j).property

theorem actualMayA_section (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS n)
    (v : Fobj (factors X I) (sourceSupport d S)) :
    actualMayA X d I h S v =
      restrictPoint X (MonoidGamma.push d I) S
        (pointA (selfEqFixedSmash X) (gradedMap d I)
          (sectionPoint X I (sourceSupport d S) v) h) := by
  have he := actualMayA_restrict X d I h S (sectionPoint X I (sourceSupport d S) v)
  rw [restrictPoint_sectionPoint] at he
  exact he

end StableAdams.MaySectionCocycle

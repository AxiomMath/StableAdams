module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionRestriction
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.PointLocality
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.MaySectionCocycle

def gradeVec (G : GrPt) : Vec G.n := ⟨G.I.val, G.I.property⟩

def sectionA (X : SmashPow.PtSSet.{u}) {G H : GrPt} (d : G ⟶ H)
    (h : HigherUnits (selfEqFixedSmash X) 0 G.I) (S : RS H.n)
    (v : Fobj (factors X (gradeVec G)) (pullback d.1 0 S)) :
    Fobj (factors X (gradeVec H)) S :=
  restrictPoint X (gradeVec H) S
    (pointA (selfEqFixedSmash X) d (sectionPoint X (gradeVec G) (pullback d.1 0 S) v) h)

theorem sectionA_actualMayA (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS n)
    (v : Fobj (factors X I) (sourceSupport d S)) :
    sectionA X (gradedMap d I) h S v = actualMayA X d I h S v :=
  (actualMayA_section X d I h S v).symm

theorem sectionA_restrict (X : SmashPow.PtSSet.{u}) {G H : GrPt} (d : G ⟶ H)
    (h : HigherUnits (selfEqFixedSmash X) 0 G.I) (S : RS H.n)
    (v : ∀ t : {t : Fin (G.n + 1) // t ≠ 0}, RV X (G.I t)) :
    sectionA X d h S (restrictPoint X (gradeVec G) (pullback d.1 0 S) v) =
      restrictPoint X (gradeVec H) S (pointA (selfEqFixedSmash X) d v h) := by
  funext s
  change pointA (selfEqFixedSmash X) d
      (sectionPoint X (gradeVec G) (pullback d.1 0 S)
        (restrictPoint X (gradeVec G) (pullback d.1 0 S) v)) h
      ⟨s.val.succ, Fin.succ_ne_zero s.val⟩ =
    pointA (selfEqFixedSmash X) d v h ⟨s.val.succ, Fin.succ_ne_zero s.val⟩
  rw [pointA_singleton, pointA_singleton]
  apply congrArg (fun z : (selfEqFixedSmash X).V
      (mu G.I (pullback d.1 0 (single ⟨s.val.succ, Fin.succ_ne_zero s.val⟩))) ↦
    (((mu_pb d.1 0 d.2.2 (single ⟨s.val.succ, Fin.succ_ne_zero s.val⟩)).trans
      (mu_single' ⟨s.val.succ, Fin.succ_ne_zero s.val⟩)) ▸ z :
        (selfEqFixedSmash X).V (H.I s.val.succ)))
  apply PtF_congr_on (selfEqFixedSmash X) G.I
  intro t ht
  have hdt : d.1 t = s.val.succ := mem_ordList_blk.mp ht
  have hu : t.val ∈ (pullback (a₀ := 0) d.1 0 S).carrier :=
    mem_pullback.mpr (Or.inr ⟨by rw [hdt]; exact s.property,
      by rw [hdt]; exact Fin.succ_ne_zero s.val⟩)
  rcases t with ⟨t, hne⟩
  cases t using Fin.cases with
  | zero => exact (hne rfl).elim
  | succ i =>
    exact sectionPoint_succ X (gradeVec G) (pullback d.1 0 S)
      (restrictPoint X (gradeVec G) (pullback d.1 0 S) v) i hu

def sectionCast (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m)
    {S T : RS m} (e : S = T) (v : Fobj (factors X I) S) :
    Fobj (factors X I) T := e ▸ v

theorem sectionCast_restrict (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m)
    {S T : RS m} (e : S = T)
    (v : ∀ t : {t : Fin (m + 1) // t ≠ 0}, RV X (I.val t)) :
    sectionCast X I e (restrictPoint X I S v) = restrictPoint X I T v := by
  subst e
  rfl

theorem sectionA_comp_restrict (X : SmashPow.PtSSet.{u}) {G H K : GrPt}
    (d : G ⟶ H) (e : H ⟶ K)
    (h : HigherUnits (selfEqFixedSmash X) 0 G.I) (S : RS K.n)
    (v : ∀ t : {t : Fin (G.n + 1) // t ≠ 0}, RV X (G.I t)) :
    sectionA X e (higherReindex (selfEqFixedSmash X) G.I H.I d.1 d.2.2 h) S
      (sectionA X d h (pullback e.1 0 S)
        (restrictPoint X (gradeVec G) (pullback d.1 0 (pullback e.1 0 S)) v)) =
      sectionA X (d ≫ e) h S
        (restrictPoint X (gradeVec G) (pullback (d ≫ e).1 0 S) v) := by
  rw [sectionA_restrict, sectionA_restrict, sectionA_restrict, pointA_comp]

theorem sectionA_comp (X : SmashPow.PtSSet.{u}) {G H K : GrPt}
    (d : G ⟶ H) (e : H ⟶ K)
    (h : HigherUnits (selfEqFixedSmash X) 0 G.I) (S : RS K.n)
    (v : Fobj (factors X (gradeVec G)) (pullback (d ≫ e).1 0 S)) :
    sectionA X e (higherReindex (selfEqFixedSmash X) G.I H.I d.1 d.2.2 h) S
      (sectionA X d h (pullback e.1 0 S)
        (sectionCast X (gradeVec G) (pullback_comp (d := d.1) e.1 e.2.1 S) v)) =
      sectionA X (d ≫ e) h S v := by
  let w := sectionPoint X (gradeVec G) (pullback (d ≫ e).1 0 S) v
  have he := sectionA_comp_restrict X d e h S w
  have hs := restrictPoint_sectionPoint X (gradeVec G) (pullback (d ≫ e).1 0 S) v
  have ht := sectionCast_restrict X (gradeVec G) (pullback_comp (d := d.1) e.1 e.2.1 S) w
  have hi := congrArg (sectionCast X (gradeVec G) (pullback_comp (d := d.1) e.1 e.2.1 S)) hs
  have hl := congrArg
    (fun z ↦ sectionA X e (higherReindex (selfEqFixedSmash X) G.I H.I d.1 d.2.2 h) S
      (sectionA X d h (pullback e.1 0 S) z)) (ht.symm.trans hi)
  have hr := congrArg (sectionA X (d ≫ e) h S) hs
  exact hl.symm.trans (he.trans hr)

theorem sectionA_id (X : SmashPow.PtSSet.{u}) (G : GrPt)
    (h : HigherUnits (selfEqFixedSmash X) 0 G.I) (S : RS G.n)
    (v : Fobj (factors X (gradeVec G)) (pullback id 0 S)) :
    sectionA X (𝟙 G) h S v = sectionCast X (gradeVec G) (pullback_id S) v := by
  let w := sectionPoint X (gradeVec G) (pullback id 0 S) v
  have he : sectionA X (𝟙 G) h S
      (restrictPoint X (gradeVec G) (pullback id 0 S) w) =
      restrictPoint X (gradeVec G) S (pointA (selfEqFixedSmash X) (𝟙 G) w h) :=
    sectionA_restrict X (𝟙 G) h S w
  have hs := restrictPoint_sectionPoint X (gradeVec G) (pullback id 0 S) v
  have hl := congrArg (sectionA X (𝟙 G) h S) hs
  have hi := congrArg (restrictPoint X (gradeVec G) S)
    (pointA_id (selfEqFixedSmash X) G w h)
  have ht := sectionCast_restrict X (gradeVec G) (pullback_id S) w
  have hr := congrArg (sectionCast X (gradeVec G) (pullback_id S)) hs
  exact hl.symm.trans (he.trans (hi.trans (ht.symm.trans hr)))

end StableAdams.MaySectionCocycle

module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionCocycle
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.MaySectionCocycle

def sectionLabels (X : SmashPow.PtSSet.{u}) (G : GrPt)
    (g : ∀ t : {t : Fin (G.n + 1) // t ≠ 0}, (selfEqFixedSmash X).M (G.I t)) :
    GK (factors X (gradeVec G)) :=
  tupleGK (factors X (gradeVec G)) (fun i ↦ g ⟨i.succ, Fin.succ_ne_zero i⟩)

theorem restrictPoint_actV (X : SmashPow.PtSSet.{u}) (G : GrPt) (S : RS G.n)
    (v : ∀ t : {t : Fin (G.n + 1) // t ≠ 0}, RV X (G.I t))
    (g : ∀ t : {t : Fin (G.n + 1) // t ≠ 0}, (selfEqFixedSmash X).M (G.I t)) :
    restrictPoint X (gradeVec G) S (actV (P := selfEqFixedSmash X) v g) =
      actF (restrictPoint X (gradeVec G) S v) (sectionLabels X G g) := by
  funext s
  change sv (g ⟨s.val.succ, Fin.succ_ne_zero s.val⟩)
      (v ⟨s.val.succ, Fin.succ_ne_zero s.val⟩) =
    gt (sectionLabels X G g) s.val (v ⟨s.val.succ, Fin.succ_ne_zero s.val⟩)
  exact (tupleGK_apply (factors X (gradeVec G))
    (fun i ↦ g ⟨i.succ, Fin.succ_ne_zero i⟩) s.val _).symm

theorem sectionA_action (X : SmashPow.PtSSet.{u}) {G H : GrPt} (d : G ⟶ H)
    (h : HigherUnits (selfEqFixedSmash X) 0 G.I)
    (l : LabCoordT (selfEqFixedSmash X) G.I) (S : RS H.n)
    (v : Fobj (factors X (gradeVec G)) (pullback d.1 0 S)) :
    sectionA X d (fun T ↦ h T * l.2 T) S (actF v (sectionLabels X G l.1)) =
      actF (sectionA X d h S v)
        (sectionLabels X H (labelReindex (selfEqFixedSmash X) G.I H.I d.1 d.2.2 h l).1) := by
  have he := sectionA_restrict X d (fun T ↦ h T * l.2 T) S
    (actV (P := selfEqFixedSmash X)
      (sectionPoint X (gradeVec G) (pullback d.1 0 S) v) l.1)
  rw [restrictPoint_actV, restrictPoint_sectionPoint, pointA_action,
    restrictPoint_actV] at he
  exact he

end StableAdams.MaySectionCocycle

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeSequence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FundamentalGroupStabilization
public import StableAdams.Tactic.Extensions

@[expose] public section

/-! The marked Adams loop through the actual simplicial colimit of May grades. -/

open CategoryTheory Limits Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "D" => mayZeroSectionGammaGradeSeq X
local notation "gradeMark(" m ")" => originalMayLiteralPositiveGradeMark p m
local notation "gradeStep(" m ")" => rz (mayZeroSectionGammaGradeTensorMap X (m+1))
local notation "gradeIota(" m ")" => rz (colimit.ι D (m+1))

private abbrev loopClass {Z : Type 1} [TopologicalSpace Z] {z : Z} (u : Path z z) :
    HomotopyGroup (Fin 1) Z z := unitFinEquiv z (pathComponentsEquiv z (ZerothHomotopy.mk u))

private theorem gradeIota_step (m : ℕ) (z : |(D).obj (m+1)|) :
    gradeIota(m+1) (gradeStep(m) z) = gradeIota(m) z := by
  have h : mayZeroSectionGammaGradeTensorMap X (m+1) ≫ colimit.ι D (m+2) = colimit.ι D (m+1) := by
    simpa only [mayZeroSectionGammaGradeSeq, Functor.ofSequence_map_homOfLE_succ] using
      colimit.w D (homOfLE (Nat.le_succ (m+1)))
  exact (rz_comp_apply _ _ z).trans (congrArg (fun f => rz f z) h)

/-- All the positive literal marks map to the same point in the realized
simplicial colimit of the stated grade diagram. -/
theorem psiFrameLabel_literalGradeColimit_mark (m : ℕ) :
    gradeIota(m) (gradeMark(m)) = gradeIota(0) (gradeMark(0)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      _ = gradeIota(m+1) (gradeStep(m) (gradeMark(m))) :=
        congrArg (gradeIota(m+1)) (originalMayLiteralPositiveGradeMark_stabilize p m).symm
      _ = gradeIota(m) (gradeMark(m)) := gradeIota_step p m _
      _ = _ := ih

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

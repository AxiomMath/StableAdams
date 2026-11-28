module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceHomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev loopClass {Y : Type 1} [TopologicalSpace Y] {y : Y} (u : Path y y) :
    HomotopyGroup (Fin 1) Y y := unitFinEquiv y (pathComponentsEquiv y (ZerothHomotopy.mk u))

private theorem loopClass_natural {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) {x : A} {y : B} (h : f x = y) (u : Path x x) :
    basedHomotopyGroupMap f h (loopClass u) = loopClass (pathPost f h u) :=
  ((congrArg (unitFinEquiv y) (pathComponentsEquiv_natural f h (ZerothHomotopy.mk u))).trans
    (unitFinEquiv_natural f h _)).symm

private theorem loopClass_htpy {Y : Type 1} [TopologicalSpace Y] {y : Y} {u v : Path y y}
    (h : u.Homotopic v) : loopClass u = loopClass v := by
  obtain ⟨H⟩ := h
  have e : Joined u v := ⟨{ toFun := H.eval
                            continuous_toFun := continuous_induced_rng.2 H.toContinuousMap.curry.continuous
                            source' := H.eval_zero
                            target' := H.eval_one }⟩
  exact congrArg (fun z => unitFinEquiv y (pathComponentsEquiv y z)) (Quotient.sound e)

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev B := (selfEqRankMonoidAction (X p) (m+1)).actionCat.singNerve
private abbrev M := SM (X p) (m+1)
private abbrev F := rz (firstVertexMap (B p m))
private abbrev C := (rz (originalMaySubdivisionCoreStage p (m+1))).comp (rz (selfEqRankBarSubdivisionInclude p (m+1)))

theorem originalMayCoreLoopOfUnit_label (g : M p m) :
    originalMayCoreLoopOfUnit p m (originalMayPositiveLabelDegree p m g) =
      loopClass (pathPost (C p m) rfl (selfEqRankBarSubdivisionLabelLoop (X p) (m+1) g)) := by
  let u := selfEqRankBarSubdivisionLabelLoop (X p) (m+1) g
  obtain ⟨h,H⟩ := selfEqRankBarSubdivisionLabelLoop_first (X p) (m+1) g
  have hbar : basedHomotopyGroupMap (F p m) h.symm (loopClass u) =
      selfEqRankMonoidBarPiOneEquiv (X p) (m+1) (ZerothHomotopy.mk g) :=
    (loopClass_natural (F p m) h.symm u).trans
      ((loopClass_htpy H).trans (selfEqRankMonoidBarPiOneEquiv_mk (X p) (m+1) g).symm)
  have hdegree : (originalMayPositiveBarPiOneUnits p m).symm (originalMayPositiveLabelDegree p m g) =
      selfEqRankMonoidBarPiOneEquiv (X p) (m+1) (ZerothHomotopy.mk g) := by
    apply (originalMayPositiveBarPiOneUnits p m).symm_apply_eq.mpr
    simp only [originalMayPositiveBarPiOneUnits, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (originalMayPositiveLabelComponentsEquiv_mk p m g).symm
  change selfEqRankBarCoreHomotopyMap p (m+1) 0 _ = _
  refine (congrArg (selfEqRankBarCoreHomotopyMap p (m+1) 0) (hdegree.trans hbar.symm)).trans ?_
  exact (selfEqRankBarCoreHomotopyMap_first p (m+1) 0 (loopClass u)).trans (loopClass_natural (C p m) rfl u)

end StableAdams.EvenPicardSpectrum.MayRectification

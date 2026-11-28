module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Units
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreePreserved
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev mark := positiveBasepoint (SM (X p) (m+1)) kcont_mul_seq
private abbrev B := singularBar (SM (X p) (m+1)) kcont_mul_seq
private abbrev step := RestrictedEndRoofComparison.rz (selfEqRankMonoidBarTensor (X p) (m+1)).singNerveMap

theorem originalMayPositiveBarPiOneUnits_stabilize (v : HomotopyGroup (Fin 1) |B p m| (mark p m)) :
    originalMayPositiveBarPiOneUnits p (m+1)
      (basedHomotopyGroupMap (step p m) (selfEqRankMonoidBarStep_mark (X p) (m+1)) v) =
      originalMayPositiveBarPiOneUnits p m v := by
  rw [originalMayPositiveBarPiOneUnits_step, originalMayPositiveUnitStabilization_eq_id]
  rfl

theorem originalMayPositiveBarPiOne_stabilize_bijective :
    Function.Bijective (basedHomotopyGroupMap (N := Fin 1) (step p m)
      (selfEqRankMonoidBarStep_mark (X p) (m+1))) := by
  let E := originalMayPositiveBarPiOneUnits p m
  let F := originalMayPositiveBarPiOneUnits p (m+1)
  have eqn : basedHomotopyGroupMap (N := Fin 1) (step p m) (selfEqRankMonoidBarStep_mark (X p) (m+1)) =
      F.symm ∘ E := funext fun x => F.eq_symm_apply.mpr (originalMayPositiveBarPiOneUnits_stabilize p m x)
  rw [eqn]
  exact F.symm.bijective.comp E.bijective

end StableAdams.EvenPicardSpectrum.MayRectification

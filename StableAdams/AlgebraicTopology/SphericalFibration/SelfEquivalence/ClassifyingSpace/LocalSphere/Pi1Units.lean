module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.UnitDegreeHom
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev mark := positiveBasepoint (SM (X p) (m+1)) kcont_mul_seq
private abbrev B := singularBar (SM (X p) (m+1)) kcont_mul_seq

def originalMayPositiveBarPiOneUnits :
    HomotopyGroup (Fin 1) |B p m| (mark p m) ≃ (PLocal.R p)ˣ :=
  (selfEqRankMonoidBarPiOneEquiv (X p) (m+1)).symm.trans (originalMayPositiveLabelComponentsEquiv p m)

theorem originalMayPositiveBarPiOneUnits_step (v : HomotopyGroup (Fin 1) |B p m| (mark p m)) :
    originalMayPositiveBarPiOneUnits p (m+1)
      (basedHomotopyGroupMap (RestrictedEndRoofComparison.rz (selfEqRankMonoidBarTensor (X p) (m+1)).singNerveMap)
        (selfEqRankMonoidBarStep_mark (X p) (m+1)) v) =
      originalMayPositiveUnitStabilization p m (originalMayPositiveBarPiOneUnits p m v) := by
  obtain ⟨c,rfl⟩ := (selfEqRankMonoidBarPiOneEquiv (X p) (m+1)).surjective v
  refine (congrArg (originalMayPositiveBarPiOneUnits p (m+1)) (selfEqRankMonoidBarPiOneEquiv_natural (X p) (m+1) c).symm).trans ?_
  simp only [originalMayPositiveBarPiOneUnits, Equiv.trans_apply, Equiv.symm_apply_apply]
  induction c using Quotient.inductionOn with
  | h x => exact (originalMayPositiveUnitStabilization_degree p m x).symm

end StableAdams.EvenPicardSpectrum.MayRectification

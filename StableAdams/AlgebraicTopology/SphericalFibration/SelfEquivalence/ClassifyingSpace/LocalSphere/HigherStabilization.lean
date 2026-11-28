module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.LoopSmash
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.SphereUnitLoop
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.MappingSpaceHomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m j : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev mark := positiveBasepoint (SM (X p) (m+1)) kcont_mul_seq
private abbrev B := singularBar (SM (X p) (m+1)) kcont_mul_seq
private abbrev step : C(|B p m|, |B p (m+1)|) := RestrictedEndRoofComparison.rz (selfEqRankMonoidBarTensor (X p) (m+1)).singNerveMap

def originalMayPositiveBarPiStep : AddCommGrpCat.of (Additive (HomotopyGroup (Fin (j+2)) |B p m| (mark p m))) ⟶
    AddCommGrpCat.of (Additive (HomotopyGroup (Fin (j+2)) |B p (m+1)| (mark p (m+1)))) :=
  AddCommGrpCat.ofHom (basedHomotopyGroupHom (N := Fin (j+2)) (x := mark p m) (y := mark p (m+1)) (step p m)
    (selfEqRankMonoidBarStep_mark (X p) (m+1))).toAdditive

theorem originalMayPositiveBarPiStep_bijective_of_smashPi
    (h : Function.Bijective (originalMayPositiveSmashPi p m (d := (2*m+2)+(j+1))
      (originalMayPositiveSphereUnitLoop p 0))) : Function.Bijective (originalMayPositiveBarPiStep p m j) := by
  let f := (selfEqTensorOneHom (X p) (m+1)).toContinuousMap
  let a := selfEqRankMonoidBarHomotopyGroupMulEquiv (X p) (m+1) j
  let b := selfEqRankMonoidBarHomotopyGroupMulEquiv (X p) ((m+1)+1) j
  let g := basedHomotopyGroupMap (N := Fin (j+1)) f (map_one (selfEqTensorOneHom (X p) (m+1)))
  have hf : Function.Bijective g := by
    apply bijective_basedHomotopyGroupMap
    have h' := originalMayPositiveTensorOne_bijective_of_smashPi p m 1 j h
    convert h' using 1
    funext x
    induction x using Quotient.inductionOn with | h v => rfl
  have eqn : basedHomotopyGroupMap (N := Fin (j+2)) (step p m) (selfEqRankMonoidBarStep_mark (X p) (m+1)) =
      b ∘ g ∘ a.symm := by
    funext x
    obtain ⟨v,rfl⟩ := a.surjective x
    simp only [Function.comp_apply, MulEquiv.symm_apply_apply]
    exact (selfEqRankMonoidBarHomotopyGroupMulEquiv_natural (X p) (m+1) j v).symm
  change Function.Bijective (basedHomotopyGroupMap (N := Fin (j+2)) (step p m) (selfEqRankMonoidBarStep_mark (X p) (m+1)))
  rw [eqn]
  exact b.bijective.comp (hf.comp a.symm.bijective)

end StableAdams.EvenPicardSpectrum.MayRectification

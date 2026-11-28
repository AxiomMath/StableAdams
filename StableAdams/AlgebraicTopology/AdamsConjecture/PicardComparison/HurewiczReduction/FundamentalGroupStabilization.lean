module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Units
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Stabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev chart := mayZeroSectionGammaRankMonoidBarIso (X p) (m+1)
private abbrev e := TopCat.homeoOfIso (SSet.toTop.mapIso (chart p m))
private abbrev b := positiveBasepoint (SM (X p) (m+1)) kcont_mul_seq
private abbrev barStep := RestrictedEndRoofComparison.rz (selfEqRankMonoidBarTensor (X p) (m+1)).singNerveMap
private abbrev gradeStep := RestrictedEndRoofComparison.rz (mayZeroSectionGammaGradeTensorMap (X p) (m+1))

def originalMayLiteralPositiveGradeMark := e p m (b p m)

private theorem square (z : _) :
    gradeStep p m (e p m z) = e p (m+1) (barStep p m z) := by
  change RestrictedEndRoofComparison.rz (mayZeroSectionGammaGradeTensorMap _ _) (RestrictedEndRoofComparison.rz (chart p m).hom z) =
    RestrictedEndRoofComparison.rz (chart p (m+1)).hom (RestrictedEndRoofComparison.rz _ z)
  rw [RestrictedEndRoofComparison.rz_comp_apply, RestrictedEndRoofComparison.rz_comp_apply, mayZeroSectionGammaRankMonoidBarIso_natural]

theorem originalMayLiteralPositiveGradeMark_stabilize :
    gradeStep p m (originalMayLiteralPositiveGradeMark p m) = originalMayLiteralPositiveGradeMark p (m+1) :=
  (square p m _).trans (congrArg (e p (m+1)) (selfEqRankMonoidBarStep_mark _ _))

private def groupChart :=
  Equiv.ofBijective (basedHomotopyGroupMap (N := Fin 1) (RestrictedEndRoofComparison.rz (chart p m).hom)
    (x := b p m) (y := originalMayLiteralPositiveGradeMark p m) rfl)
    (bijective_basedHomotopyGroupMap _ _ ((IsWeakHomotopyEquivalence.of_homeomorph (e p m)).2 0 _))

def originalMayLiteralPositiveGradePiOneUnits :=
  (groupChart p m).symm.trans (originalMayPositiveBarPiOneUnits p m)

theorem originalMayLiteralPositiveGradePiOneUnits_stabilize (v : _) :
    originalMayLiteralPositiveGradePiOneUnits p (m+1) (basedHomotopyGroupMap (gradeStep p m)
      (originalMayLiteralPositiveGradeMark_stabilize p m) v) = originalMayLiteralPositiveGradePiOneUnits p m v := by
  obtain ⟨v, rfl⟩ := (groupChart p m).surjective v
  let u := RestrictedEndRoofComparison.rz (chart p m).hom
  let u' := RestrictedEndRoofComparison.rz (chart p (m+1)).hom
  let h := selfEqRankMonoidBarStep_mark (X p) (m+1)
  have commute : basedHomotopyGroupMap (gradeStep p m) (originalMayLiteralPositiveGradeMark_stabilize p m)
      (groupChart p m v) = groupChart p (m+1) (basedHomotopyGroupMap (barStep p m) h v) := by
    let k := (gradeStep p m).comp u
    have hk : k (b p m) = originalMayLiteralPositiveGradeMark p (m+1) :=
      originalMayLiteralPositiveGradeMark_stabilize p m
    exact (basedHomotopyGroupMap_eq_comp k _ u (fun _ => rfl) hk rfl _ v).symm.trans
      (basedHomotopyGroupMap_eq_comp k u' _ (square p m) hk h rfl v)
  rw [commute]
  exact (congrArg (originalMayPositiveBarPiOneUnits p (m+1))
    ((groupChart p (m+1)).symm_apply_apply _)).trans
      ((originalMayPositiveBarPiOneUnits_stabilize p m v).trans
        (congrArg (originalMayPositiveBarPiOneUnits p m) ((groupChart p m).symm_apply_apply v)).symm)

theorem originalMayLiteralPositiveGradePiOne_stabilize_bijective :
    Function.Bijective (basedHomotopyGroupMap (N := Fin 1) (gradeStep p m)
      (originalMayLiteralPositiveGradeMark_stabilize p m)) := by
  let E := originalMayLiteralPositiveGradePiOneUnits p m
  let F := originalMayLiteralPositiveGradePiOneUnits p (m+1)
  have eqn : basedHomotopyGroupMap (N := Fin 1) (gradeStep p m)
      (originalMayLiteralPositiveGradeMark_stabilize p m) = F.symm ∘ E :=
    funext fun x => F.eq_symm_apply.mpr (originalMayLiteralPositiveGradePiOneUnits_stabilize p m x)
  rw [eqn]
  exact F.symm.bijective.comp E.bijective

end StableAdams.EvenPicardSpectrum.MayRectification

module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.LoopSmash
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.SphereUnitLoop
import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.CubeUnitHomotopyGroup
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.BijectiveOfLocalizedTensor
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData
noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime]

theorem originalMayPositiveSmashPi_bijective_in_range (m d : ℕ) (hr : d+2 ≤ 2*(2*m+2)-2) :
    Function.Bijective (originalMayPositiveSmashPi p m (d := d+2) (originalMayPositiveSphereUnitLoop p 0)) :=
  originalMayPositiveSmashPi_bijective_of_cubeUnitEquiv p m d hr
    (originalMayPositiveCubeUnitTensorPi p m d) (originalMayPositiveCubeUnitTensorPi p (m+1) (d+2))
    (originalMayPositiveCubeUnitTensorPi_one_tmul p m d)
    (originalMayPositiveCubeUnitTensorPi_one_tmul p (m+1) (d+2))

theorem originalMayPositiveSmashPi_shift_bijective_in_range (m j : ℕ) (hr : j+1+2 ≤ 2*(m+1)) :
    Function.Bijective (originalMayPositiveSmashPi p m (d := (2*m+2)+(j+1)) (originalMayPositiveSphereUnitLoop p 0)) := by
  have H (a b : ℕ) [NeZero a] [NeZero b] (h : a = b) :
      Function.Bijective (originalMayPositiveSmashPi p m (d := a) (originalMayPositiveSphereUnitLoop p 0)) ↔
      Function.Bijective (originalMayPositiveSmashPi p m (d := b) (originalMayPositiveSphereUnitLoop p 0)) := by
    subst b
    rfl
  exact (H _ ((2*m+(j+1))+2) (by omega)).mpr
    (originalMayPositiveSmashPi_bijective_in_range p m (2*m+(j+1)) (by omega))

end StableAdams.SectionedFibrationClassification.CBar

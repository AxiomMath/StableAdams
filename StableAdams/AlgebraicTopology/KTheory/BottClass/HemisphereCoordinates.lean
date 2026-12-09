module

public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.AlgebraicTopology.KTheory.BottClass.Projection
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Coordinates of the literal Bott equator and hemispheres

The chosen suspension homeomorphism places the equator at height zero and
uses the standard oriented complex coordinate in its first two slots.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix

private theorem finSuccFst (s : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    (Suspension.euclideanFinSuccL2 2 s).fst i = s (Fin.castAdd 1 i) := by
  rfl

private theorem finSuccSnd (s : EuclideanSpace ℝ (Fin 3)) :
    (Suspension.euclideanFinSuccL2 2 s).snd = s 2 := by
  rfl

private theorem targetMkL2 (t : unitInterval) (u : CircleOne) :
    Suspension.euclideanFinSuccL2 2
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
        (Suspension.mk t u)).1 = Suspension.sphereVector (t, u) := by
  change (Suspension.euclideanFinSuccL2 2)
    ((Suspension.euclideanFinSuccL2 2).symm (Suspension.sphereVector (t, u))) = _
  simp

private theorem targetMkHeight (t : unitInterval) (u : CircleOne) :
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
      (Suspension.mk t u)).1 2) = Suspension.sphereHeight t := by
  have h := congrArg (fun v : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) => v.snd)
    (targetMkL2 t u)
  simpa only [finSuccSnd, Suspension.sphereVector, WithLp.toLp_snd] using h

private theorem targetMkFst (t : unitInterval) (u : CircleOne) (i : Fin 2) :
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
      (Suspension.mk t u)).1 (Fin.castAdd 1 i)) = Suspension.sphereRadius t * u.1 i := by
  have h := congrArg (fun v : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) => v.fst i)
    (targetMkL2 t u)
  simpa only [finSuccFst, Suspension.sphereVector, WithLp.toLp_fst,
    PiLp.smul_apply, smul_eq_mul] using h

private theorem sphereHeight_eq_time (s : SphereTwo) :
    s.1 2 = 2 * ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm s) :
      unitInterval) : ℝ) - 1 := by
  obtain ⟨t, u, hu⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm s)
  have hs : StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
      (Suspension.mk t u) = s := by
    rw [← hu]
    exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).apply_symm_apply s
  rw [← hs]
  simpa only [targetMkHeight, Homeomorph.symm_apply_apply,
    StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk, Suspension.sphereHeight]

/-- The suspension upper hemisphere has nonnegative third Euclidean coordinate. -/
theorem bottUpperHeight_nonneg (s : Upper) : 0 ≤ s.1.1 2 := by
  have hs := sphereHeight_eq_time s.1
  have hu := s.2
  change (1 / 2 : ℝ) ≤
    ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm s.1) :
      unitInterval) : ℝ) at hu
  linarith

/-- The suspension lower hemisphere has nonpositive third Euclidean coordinate. -/
theorem bottLowerHeight_nonpos (s : Lower) : s.1.1 2 ≤ 0 := by
  have hs := sphereHeight_eq_time s.1
  have hl := s.2
  change
    ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm s.1) :
      unitInterval) : ℝ) ≤ 1 / 2 at hl
  linarith

/-- The exact suspension equator lies in the horizontal plane. -/
theorem bottEquatorHeight_zero (u : CircleOne) :
    ((circleToEquator u).1.1 2) = 0 := by
  change ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
    (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u)).1 2) = 0
  rw [targetMkHeight]
  norm_num [Suspension.sphereHeight, StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime]

private theorem equator_fst (u : CircleOne) (i : Fin 2) :
    ((circleToEquator u).1.1 (Fin.castAdd 1 i)) = u.1 i := by
  change ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
    (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u)).1
      (Fin.castAdd 1 i)) = u.1 i
  rw [targetMkFst]
  norm_num [Suspension.sphereRadius, Suspension.sphereHeight,
    StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime]

private theorem complexCircleToCircleOne_re (u : Circle) :
    (complexCircleToCircleOne u).1 0 = (u : ℂ).re := by rfl
private theorem complexCircleToCircleOne_im (u : Circle) :
    (complexCircleToCircleOne u).1 1 = (u : ℂ).im := by rfl

/-- The exact equator parameterization preserves the standard complex coordinate. -/
theorem bottEquatorComplex_eq_coe (u : Circle) :
    sphereTwo_complex (circleToEquator (complexCircleToCircleOne u)).1 = (u : ℂ) := by
  apply Complex.ext
  · rw [sphereTwo_complex_re]
    change ((circleToEquator (complexCircleToCircleOne u)).1.1 (Fin.castAdd 1 0)) = _
    rw [equator_fst]
    exact complexCircleToCircleOne_re u
  · rw [sphereTwo_complex_im]
    change ((circleToEquator (complexCircleToCircleOne u)).1.1 (Fin.castAdd 1 1)) = _
    rw [equator_fst]
    exact complexCircleToCircleOne_im u

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

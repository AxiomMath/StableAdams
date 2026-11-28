module

public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The exact equator is the literal Euclidean unit circle

The half-time suspension slice gives a homeomorphism from the Euclidean
unit circle to the common equator of the two closed two-sphere hemispheres.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ProductDiskCharacteristic

private theorem halfTime_ne_zero :
    StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime ≠ 0 := by
  intro h
  have hr := congrArg Subtype.val h
  norm_num [StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime] at hr

private theorem halfTime_ne_one :
    StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime ≠ 1 := by
  intro h
  have hr := congrArg Subtype.val h
  norm_num [StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime] at hr

/-- The half-time circle slice is injective in the exact two-sphere equator. -/
theorem circleToEquator_injective : Function.Injective circleToEquator := by
  intro u v huv
  have hs : Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u =
      Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime v := by
    apply (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).injective
    exact congrArg Subtype.val huv
  have hrepresentative :
      Suspension.sphereRepresentative
          (StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, u) =
        Suspension.sphereRepresentative
          (StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, v) := by
    have h := congrArg (Suspension.sphereMap (E := E 2)) hs
    simpa only [Suspension.sphereMap_mk] using h
  have hrel := Suspension.sphereRepresentative_eq_imp_rel
    (StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, u)
    (StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime, v) hrepresentative
  rcases hrel.2 with h0 | h1 | huv'
  · exact False.elim (halfTime_ne_zero h0)
  · exact False.elim (halfTime_ne_one h1)
  · exact huv'

/-- Every point of the exact equator has a half-time circle representative. -/
theorem circleToEquator_surjective : Function.Surjective circleToEquator := by
  intro y
  obtain ⟨t, u, hu⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm y.1)
  have ht : t = StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime := by
    have h := y.2
    change StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm y.1) =
        StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime at h
    rw [hu] at h
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using h
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)
    (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u) = y.1
  rw [← ht, ← hu]
  exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).apply_symm_apply y.1

/-- The equator of the exact two-sphere is homeomorphic to the literal
Euclidean unit circle used as the loop domain. -/
def circleEquatorHomeomorph : CircleOne ≃ₜ Equator := by
  let e : CircleOne ≃ Equator :=
    Equiv.ofBijective circleToEquator
      ⟨circleToEquator_injective, circleToEquator_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) circleToEquator.continuous

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

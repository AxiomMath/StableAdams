module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HemisphereTrivialization
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The common equator of the exact two-sphere hemispheres

The literal sphere circle parametrizes the equator of the two closed
hemispheres. Both hemisphere inclusions agree there, so restricting any finite
projection family by either route gives exactly the same circle family.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere
open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.ProductDiskCharacteristic

/-- The literal one-sphere parametrizing the target equator. -/
abbrev CircleOne : Type := S 2

/-- The common equator as a subspace of the exact two-sphere. -/
abbrev Equator : Type := targetEquator 2 (by norm_num)

private theorem equator_mem_upper (y : Equator) :
    y.1 ∈ upperTargetHemisphere 2 (by norm_num) := by
  have hy := congrArg Subtype.val y.2
  change (((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm y.1) :
    unitInterval) : ℝ)) = (1 / 2 : ℝ) at hy
  change (1 / 2 : ℝ) ≤ (((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm y.1) :
    unitInterval) : ℝ))
  exact le_of_eq hy.symm

private theorem equator_mem_lower (y : Equator) :
    y.1 ∈ lowerTargetHemisphere 2 (by norm_num) := by
  have hy := congrArg Subtype.val y.2
  change (((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm y.1) :
    unitInterval) : ℝ)) = (1 / 2 : ℝ) at hy
  change (((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm y.1) :
    unitInterval) : ℝ)) ≤ (1 / 2 : ℝ)
  exact le_of_eq hy

/-- Include the common equator into the upper closed hemisphere. -/
def equatorToUpper : C(Equator, Upper) :=
  ⟨fun y => ⟨y.1, equator_mem_upper y⟩, by
    apply Continuous.subtype_mk
    exact continuous_subtype_val⟩

/-- Include the common equator into the lower closed hemisphere. -/
def equatorToLower : C(Equator, Lower) :=
  ⟨fun y => ⟨y.1, equator_mem_lower y⟩, by
    apply Continuous.subtype_mk
    exact continuous_subtype_val⟩

/-- The standard unit circle parametrizes the exact target equator. -/
def circleToEquator : C(CircleOne, Equator) := by
  refine ⟨fun u => ⟨StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num) (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u), ?_⟩, ?_⟩
  · change StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm
        (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
          (by norm_num) (Suspension.mk StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime u))) =
        StableAdams.SphereKTheory.JoinProductDiskBoundary.halfTime
    rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).symm_apply_apply]
    rfl
  · apply Continuous.subtype_mk
    exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2 (by norm_num)).continuous.comp
      (Suspension.continuous_mk.comp (continuous_const.prodMk continuous_id))

/-- The equatorial circle viewed in the upper hemisphere. -/
def circleToUpper : C(CircleOne, Upper) := equatorToUpper.comp circleToEquator

/-- The equatorial circle viewed in the lower hemisphere. -/
def circleToLower : C(CircleOne, Lower) := equatorToLower.comp circleToEquator

/-- The two hemisphere inclusions describe the same points of the sphere. -/
theorem circleToUpper_lower_agree (u : CircleOne) :
    upperInclusion (circleToUpper u) = lowerInclusion (circleToLower u) := rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

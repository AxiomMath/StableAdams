module

public import StableAdams.AlgebraicTopology.KTheory.Wedge.SuspensionArms
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Wedge.SuspensionGluing
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The actual suspended fat-wedge K₀ restriction is split surjective

The two suspended axis projections of the product are corrected by the
shared meridian. On each suspended arm, the opposite projection is exactly
that meridian; stable gluing detects equality from these two restrictions.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.HopfSuspensionHemisphere

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def timeMap (Z : Type) [TopologicalSpace Z] : C(Suspension Z, unitInterval) :=
  ⟨suspensionTime, continuous_suspensionTime⟩

/-- Pull the first suspended coordinate back to the first wedge axis. -/
def suspendedFirstProjection (x₀ : X) (y₀ : Y) :
    C(Suspension (X × Y), Suspension (Space x₀ y₀)) :=
  (suspensionFirstAxis x₀ y₀).comp (Suspension.map (productFirst X Y))

/-- Pull the second suspended coordinate back to the second wedge axis. -/
def suspendedSecondProjection (x₀ : X) (y₀ : Y) :
    C(Suspension (X × Y), Suspension (Space x₀ y₀)) :=
  (suspensionSecondAxis x₀ y₀).comp (Suspension.map (productSecond X Y))

/-- The time-dependent shared meridian of the suspended product. -/
def suspendedMeridianProjection (x₀ : X) (y₀ : Y) :
    C(Suspension (X × Y), Suspension (Space x₀ y₀)) :=
  (suspensionWedgeMeridian x₀ y₀).comp (timeMap (X × Y))

/-- Explicit additive extension of an actual suspended-wedge projection class. -/
def suspendedRestrictionExtension (x₀ : X) (y₀ : Y) :
    KZeroSpace (Suspension (Space x₀ y₀)) →+
      KZeroSpace (Suspension (X × Y)) :=
  KZeroSpace.map (suspendedFirstProjection x₀ y₀) +
    KZeroSpace.map (suspendedSecondProjection x₀ y₀) -
      KZeroSpace.map (suspendedMeridianProjection x₀ y₀)

private theorem suspendedFirstProjection_firstAxis (x₀ : X) (y₀ : Y) :
    (suspendedFirstProjection x₀ y₀).comp
      ((Suspension.map (inclusion x₀ y₀)).comp (suspensionFirstAxis x₀ y₀)) =
        suspensionFirstAxis x₀ y₀ := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, x, rfl⟩ := Suspension.exists_rep z
  rfl

private theorem suspendedSecondProjection_firstAxis (x₀ : X) (y₀ : Y) :
    (suspendedSecondProjection x₀ y₀).comp
      ((Suspension.map (inclusion x₀ y₀)).comp (suspensionFirstAxis x₀ y₀)) =
        (suspensionWedgeMeridian x₀ y₀).comp (timeMap X) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, x, rfl⟩ := Suspension.exists_rep z
  change Suspension.mk t (secondAxis x₀ y₀ y₀) =
    Suspension.mk t (wedgePoint x₀ y₀)
  rw [secondAxis_basepoint]

private theorem suspendedMeridianProjection_firstAxis (x₀ : X) (y₀ : Y) :
    (suspendedMeridianProjection x₀ y₀).comp
      ((Suspension.map (inclusion x₀ y₀)).comp (suspensionFirstAxis x₀ y₀)) =
        (suspensionWedgeMeridian x₀ y₀).comp (timeMap X) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, x, rfl⟩ := Suspension.exists_rep z
  rfl

private theorem suspendedFirstProjection_secondAxis (x₀ : X) (y₀ : Y) :
    (suspendedFirstProjection x₀ y₀).comp
      ((Suspension.map (inclusion x₀ y₀)).comp (suspensionSecondAxis x₀ y₀)) =
        (suspensionWedgeMeridian x₀ y₀).comp (timeMap Y) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, y, rfl⟩ := Suspension.exists_rep z
  change Suspension.mk t (firstAxis x₀ y₀ x₀) =
    Suspension.mk t (wedgePoint x₀ y₀)
  rw [firstAxis_basepoint]

private theorem suspendedSecondProjection_secondAxis (x₀ : X) (y₀ : Y) :
    (suspendedSecondProjection x₀ y₀).comp
      ((Suspension.map (inclusion x₀ y₀)).comp (suspensionSecondAxis x₀ y₀)) =
        suspensionSecondAxis x₀ y₀ := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, y, rfl⟩ := Suspension.exists_rep z
  rfl

private theorem suspendedMeridianProjection_secondAxis (x₀ : X) (y₀ : Y) :
    (suspendedMeridianProjection x₀ y₀).comp
      ((Suspension.map (inclusion x₀ y₀)).comp (suspensionSecondAxis x₀ y₀)) =
        (suspensionWedgeMeridian x₀ y₀).comp (timeMap Y) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, y, rfl⟩ := Suspension.exists_rep z
  rfl


private theorem map_three_apply {A B D E : Type}
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [TopologicalSpace E]
    (a : C(A, B)) (b : C(B, D)) (c : C(D, E))
    (v : KZeroSpace E) :
    KZeroSpace.map a (KZeroSpace.map b (KZeroSpace.map c v)) =
      KZeroSpace.map (c.comp (b.comp a)) v := by
  calc
    _ = KZeroSpace.map (b.comp a) (KZeroSpace.map c v) :=
      (DFunLike.congr_fun (KZeroSpace.map_comp a b) (KZeroSpace.map c v)).symm
    _ = KZeroSpace.map (c.comp (b.comp a)) v :=
      (DFunLike.congr_fun (KZeroSpace.map_comp (b.comp a) c) v).symm

@[simp] theorem suspendedRestrictionExtension_apply (x₀ : X) (y₀ : Y)
    (c : KZeroSpace (Suspension (Space x₀ y₀))) :
    suspendedRestrictionExtension x₀ y₀ c =
      KZeroSpace.map (suspendedFirstProjection x₀ y₀) c +
        KZeroSpace.map (suspendedSecondProjection x₀ y₀) c -
          KZeroSpace.map (suspendedMeridianProjection x₀ y₀) c := rfl

/-- The extension restricts to the original class on the first suspended arm. -/
theorem suspendedRestrictionExtension_firstAxis (x₀ : X) (y₀ : Y)
    (c : KZeroSpace (Suspension (Space x₀ y₀))) :
    KZeroSpace.map (suspensionFirstAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (suspendedRestrictionExtension x₀ y₀ c)) =
          KZeroSpace.map (suspensionFirstAxis x₀ y₀) c := by
  have hA : KZeroSpace.map (suspensionFirstAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (KZeroSpace.map (suspendedFirstProjection x₀ y₀) c)) =
          KZeroSpace.map (suspensionFirstAxis x₀ y₀) c := by
    rw [map_three_apply, suspendedFirstProjection_firstAxis]
  have hB : KZeroSpace.map (suspensionFirstAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (KZeroSpace.map (suspendedSecondProjection x₀ y₀) c)) =
          KZeroSpace.map ((suspensionWedgeMeridian x₀ y₀).comp (timeMap X)) c := by
    rw [map_three_apply, suspendedSecondProjection_firstAxis]
  have hM : KZeroSpace.map (suspensionFirstAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (KZeroSpace.map (suspendedMeridianProjection x₀ y₀) c)) =
          KZeroSpace.map ((suspensionWedgeMeridian x₀ y₀).comp (timeMap X)) c := by
    rw [map_three_apply, suspendedMeridianProjection_firstAxis]
  rw [suspendedRestrictionExtension_apply]
  simp only [map_sub, map_add]
  rw [hA, hB, hM]
  abel

/-- The extension restricts to the original class on the second suspended arm. -/
theorem suspendedRestrictionExtension_secondAxis (x₀ : X) (y₀ : Y)
    (c : KZeroSpace (Suspension (Space x₀ y₀))) :
    KZeroSpace.map (suspensionSecondAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (suspendedRestrictionExtension x₀ y₀ c)) =
          KZeroSpace.map (suspensionSecondAxis x₀ y₀) c := by
  have hA : KZeroSpace.map (suspensionSecondAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (KZeroSpace.map (suspendedFirstProjection x₀ y₀) c)) =
          KZeroSpace.map ((suspensionWedgeMeridian x₀ y₀).comp (timeMap Y)) c := by
    rw [map_three_apply, suspendedFirstProjection_secondAxis]
  have hB : KZeroSpace.map (suspensionSecondAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (KZeroSpace.map (suspendedSecondProjection x₀ y₀) c)) =
          KZeroSpace.map (suspensionSecondAxis x₀ y₀) c := by
    rw [map_three_apply, suspendedSecondProjection_secondAxis]
  have hM : KZeroSpace.map (suspensionSecondAxis x₀ y₀)
      (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
        (KZeroSpace.map (suspendedMeridianProjection x₀ y₀) c)) =
          KZeroSpace.map ((suspensionWedgeMeridian x₀ y₀).comp (timeMap Y)) c := by
    rw [map_three_apply, suspendedMeridianProjection_secondAxis]
  rw [suspendedRestrictionExtension_apply]
  simp only [map_sub, map_add]
  rw [hA, hB, hM]
  abel

/-- Genuine projection-cycle K₀ restriction along the suspended inclusion
has an explicit additive right inverse. -/
theorem suspendedRestrictionExtension_rightInverse [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y)
    (c : KZeroSpace (Suspension (Space x₀ y₀))) :
    KZeroSpace.map (Suspension.map (inclusion x₀ y₀))
      (suspendedRestrictionExtension x₀ y₀ c) = c := by
  apply suspendedAxisRestrictionInjective x₀ y₀
  apply Prod.ext
  · exact suspendedRestrictionExtension_firstAxis x₀ y₀ c
  · exact suspendedRestrictionExtension_secondAxis x₀ y₀ c

theorem suspendedRestriction_surjective [T2Space X] [T2Space Y]
    (x₀ : X) (y₀ : Y) :
    Function.Surjective (KZeroSpace.map (Suspension.map (inclusion x₀ y₀))) := by
  intro c
  exact ⟨suspendedRestrictionExtension x₀ y₀ c,
    suspendedRestrictionExtension_rightInverse x₀ y₀ c⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge

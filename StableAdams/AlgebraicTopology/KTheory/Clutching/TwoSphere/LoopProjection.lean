module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HomotopicTransitions
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Endpoints
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {N : ℕ}

def loopRotationCylinder (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionFamily (CircleOne × unitInterval) (Fin (N + N)) :=
  rotationFamily (UnitaryMatrices.toFullProjectionIso U)

private def loopRotationCylinderMap (U : C(CircleOne, UnitaryMatrices N)) :
    unitInterval × CircleOne → Matrix (Fin (N + N)) (Fin (N + N)) ℂ :=
  fun tu => loopRotationCylinder U (tu.2, tu.1)

private theorem loopRotationCylinderMap_respects
    (U : C(CircleOne, UnitaryMatrices N))
    (a b : unitInterval × CircleOne) (h : Suspension.Rel CircleOne a b) :
    loopRotationCylinderMap U a = loopRotationCylinderMap U b := by
  obtain ⟨ht, hc⟩ := h
  change a.1 = b.1 at ht
  rcases hc with hzero | hone | hu
  · have hbzero : b.1 = 0 := ht ▸ hzero
    rw [show a = (a.1,a.2) by rfl, hzero,
      show b = (b.1,b.2) by rfl, hbzero]
    simp only [loopRotationCylinderMap, loopRotationCylinder,
      rotationFamily_zero, fullFamily_apply]
  · have hbone : b.1 = 1 := ht ▸ hone
    rw [show a = (a.1,a.2) by rfl, hone,
      show b = (b.1,b.2) by rfl, hbone]
    simp only [loopRotationCylinderMap, loopRotationCylinder,
      rotationFamily_one, fullFamily_apply]
  · rcases a with ⟨ta, ua⟩
    rcases b with ⟨tb, ub⟩
    dsimp at ht hu ⊢
    subst tb
    subst ub
    rfl

/-- A genuine continuous Hermitian projection on the suspension of the
literal circle, built from an arbitrary finite unitary loop. -/
def loopSuspensionProjection (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionFamily (Suspension CircleOne) (Fin (N + N)) where
  toFun := Suspension.lift (loopRotationCylinderMap U)
    (loopRotationCylinderMap_respects U)
  continuous_toFun := by
    apply Suspension.continuous_lift
    exact (loopRotationCylinder U).continuous.comp
      (continuous_snd.prodMk continuous_fst)
  isProjection s := by
    obtain ⟨t, u, rfl⟩ := Suspension.exists_rep s
    exact (loopRotationCylinder U).isProjection (u, t)

/-- The explicit unitary-loop projection on the benchmark's literal
Euclidean metric two-sphere. -/
def loopSphereProjection (U : C(CircleOne, UnitaryMatrices N)) :
    ProjectionFamily SphereTwo (Fin (N + N)) :=
  (loopSuspensionProjection U).pullback
    ⟨(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm,
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm.continuous⟩

abbrev LowerHalfCylinder : Type :=
  {tu : unitInterval × CircleOne // (tu.1 : ℝ) ≤ 1 / 2}

abbrev UpperHalfCylinder : Type :=
  {tu : unitInterval × CircleOne // (1 / 2 : ℝ) ≤ tu.1}

def lowerHalfCylinderMap : C(LowerHalfCylinder, Lower) := by
  refine ⟨fun tu => ⟨StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num) (Suspension.mk tu.1.1 tu.1.2), ?_⟩, ?_⟩
  · change ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm
          (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num) (Suspension.mk tu.1.1 tu.1.2))) : unitInterval) : ℝ) ≤ 1 / 2
    rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm_apply_apply]
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using tu.2
  · apply Continuous.subtype_mk
    exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).continuous.comp
        (Suspension.continuous_mk.comp continuous_subtype_val)

def upperHalfCylinderMap : C(UpperHalfCylinder, Upper) := by
  refine ⟨fun tu => ⟨StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num) (Suspension.mk tu.1.1 tu.1.2), ?_⟩, ?_⟩
  · change (1 / 2 : ℝ) ≤ ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm
          (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
            (by norm_num) (Suspension.mk tu.1.1 tu.1.2))) : unitInterval) : ℝ)
    rw [(StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm_apply_apply]
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using tu.2
  · apply Continuous.subtype_mk
    exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).continuous.comp
        (Suspension.continuous_mk.comp continuous_subtype_val)

theorem lowerHalfCylinderMap_surjective :
    Function.Surjective lowerHalfCylinderMap := by
  intro y
  obtain ⟨t, u, htu⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm y.1)
  have ht : (t : ℝ) ≤ 1 / 2 := by
    have hy := y.2
    change ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm y.1) : unitInterval) : ℝ) ≤ 1 / 2 at hy
    rw [htu] at hy
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using hy
  refine ⟨⟨(t, u), ht⟩, ?_⟩
  apply Subtype.ext
  change StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num) (Suspension.mk t u) = y.1
  rw [← htu]
  exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).apply_symm_apply y.1

theorem upperHalfCylinderMap_surjective :
    Function.Surjective upperHalfCylinderMap := by
  intro y
  obtain ⟨t, u, htu⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm y.1)
  have ht : (1 / 2 : ℝ) ≤ t := by
    have hy := y.2
    change (1 / 2 : ℝ) ≤ ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
      ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm y.1) : unitInterval) : ℝ) at hy
    rw [htu] at hy
    simpa only [StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_mk] using hy
  refine ⟨⟨(t, u), ht⟩, ?_⟩
  apply Subtype.ext
  change StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num) (Suspension.mk t u) = y.1
  rw [← htu]
  exact (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
    (by norm_num)).apply_symm_apply y.1

theorem lowerHalfCylinderMap_isQuotientMap :
    Topology.IsQuotientMap lowerHalfCylinderMap := by
  have hc : IsClosed ({tu : unitInterval × CircleOne |
      (tu.1 : ℝ) ≤ 1 / 2}) :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have : CompactSpace LowerHalfCylinder := isCompact_iff_compactSpace.mp hc.isCompact
  exact Topology.IsQuotientMap.of_surjective_continuous
    lowerHalfCylinderMap_surjective lowerHalfCylinderMap.continuous

theorem upperHalfCylinderMap_isQuotientMap :
    Topology.IsQuotientMap upperHalfCylinderMap := by
  have hc : IsClosed ({tu : unitInterval × CircleOne |
      (1 / 2 : ℝ) ≤ tu.1}) :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have : CompactSpace UpperHalfCylinder := isCompact_iff_compactSpace.mp hc.isCompact
  exact Topology.IsQuotientMap.of_surjective_continuous
    upperHalfCylinderMap_surjective upperHalfCylinderMap.continuous

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

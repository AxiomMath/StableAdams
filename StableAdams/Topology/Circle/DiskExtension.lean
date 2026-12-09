module

import all TauCeti.Topology.Homotopy.Extension.Ball

import all TauCeti.Topology.Homotopy.Extension.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Circle.EuclideanSimplyConnectedTarget
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Extend a literal circle map over its closed Euclidean disk

The unit circle sits as the boundary of the literal closed two-disk.
The checked closed-ball homotopy extension property extends a homotopy
from a constant circle map to any map into a continuous disk filling.
In a simply connected target the required circle homotopy is automatic.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open Metric

/-- Inclusion of the exact Euclidean one-sphere into the closed two-disk. -/
def circleToDisk (z : CircleOne) : DiskTwo :=
  ⟨z.1, Metric.sphere_subset_closedBall z.2⟩

theorem continuous_circleToDisk : Continuous circleToDisk := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- The unit-sphere boundary as a subset of the literal closed disk. -/
def diskBoundarySet : Set DiskTwo :=
  {x | (x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1}

/-- The literal circle is precisely the boundary subtype of the disk. -/
def circleDiskBoundaryHomeomorph : CircleOne ≃ₜ diskBoundarySet where
  toFun z := ⟨circleToDisk z, z.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_circleToDisk
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

private theorem diskBoundarySet_isClosed : IsClosed diskBoundarySet :=
  isClosed_sphere.preimage continuous_subtype_val

private theorem diskBoundarySet_hasHomotopyExtensionProperty :
    TauCeti.HasHomotopyExtensionProperty diskBoundarySet :=
  TauCeti.hasHomotopyExtensionProperty_sphere_closedBall

/-- A homotopy from a constant literal-circle map to `f` produces an
extension over the literal closed two-disk with exact boundary values. -/
theorem exists_diskExtension_of_homotopic_const
    {Y : Type*} [TopologicalSpace Y]
    (y₀ : Y) (f : C(CircleOne, Y))
    (h : (ContinuousMap.const CircleOne y₀).Homotopic f) :
    ∃ F : C(DiskTwo, Y), ∀ z : CircleOne, F (circleToDisk z) = f z := by
  obtain ⟨H⟩ := h
  let hBoundary : C(unitInterval × diskBoundarySet, Y) :=
    H.toContinuousMap.comp
      ⟨fun ta => (ta.1, circleDiskBoundaryHomeomorph.symm ta.2),
        continuous_fst.prodMk
          (circleDiskBoundaryHomeomorph.symm.continuous.comp continuous_snd)⟩
  have hzero : ∀ a : diskBoundarySet,
      hBoundary (0, a) = (ContinuousMap.const DiskTwo y₀) a := by
    intro a
    change H (0, circleDiskBoundaryHomeomorph.symm a) = y₀
    exact H.map_zero_left _
  obtain ⟨G, _, hG⟩ :=
    diskBoundarySet_hasHomotopyExtensionProperty.exists_extension_of_isClosed
      diskBoundarySet_isClosed (ContinuousMap.const DiskTwo y₀)
      hBoundary hzero
  let F : C(DiskTwo, Y) :=
    ⟨fun x => G (1, x),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F, ?_⟩
  intro z
  have hz := hG 1 (circleDiskBoundaryHomeomorph z)
  change G (1, circleToDisk z) =
    H (1, circleDiskBoundaryHomeomorph.symm
      (circleDiskBoundaryHomeomorph z)) at hz
  rw [circleDiskBoundaryHomeomorph.symm_apply_apply] at hz
  exact hz.trans (H.map_one_left z)

/-- Every continuous map from the literal Euclidean one-sphere to a
simply connected space extends over its literal closed two-disk. -/
theorem exists_diskExtension_of_simplyConnected
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (f : C(CircleOne, Y)) (y₀ : Y) :
    ∃ F : C(DiskTwo, Y), ∀ z : CircleOne, F (circleToDisk z) = f z :=
  exists_diskExtension_of_homotopic_const y₀ f
    (circleOneMap_homotopic_anyConst_of_simplyConnected f y₀).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

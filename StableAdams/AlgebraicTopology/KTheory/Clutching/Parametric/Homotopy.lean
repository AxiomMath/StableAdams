module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjection
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Basic
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HomotopicTransitions
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# K₀ homotopy invariance of a parametric finite clutch projection

A jointly continuous homotopy of full finite unitary loops gives a finite
projection family over a sphere-time cylinder. Compact-base K₀ homotopy
invariance identifies the two actual endpoint clutch classes.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [LocallyCompactSpace X] [LocallyCompactSpace Y]
variable {N : ℕ}

/-- Pull back a full finite unitary loop in its external parameter. -/
def parametricUnitaryLoopPullback (f : C(Y, X))
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(Y × CircleOne, UnitaryMatrices N) :=
  U.comp ⟨fun p => (f p.1, p.2),
    (f.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- The explicit finite clutch projection is natural in the external parameter. -/
theorem parametricLoopSphereProjection_pullback_apply
    (f : C(Y, X)) (U : C(X × CircleOne, UnitaryMatrices N))
    (p : Y × SphereTwo) :
    parametricLoopSphereProjection (parametricUnitaryLoopPullback f U) p =
      parametricLoopSphereProjection U (f p.1, p.2) := by
  rcases p with ⟨y,s⟩
  change parametricLoopSuspensionProjection (parametricUnitaryLoopPullback f U)
      (y, (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm s) =
    parametricLoopSuspensionProjection U
      (f y, (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
        (by norm_num)).symm s)
  obtain ⟨t,u,hs⟩ := Suspension.exists_rep
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
      (by norm_num)).symm s)
  rw [hs]
  change
    (parametricLoopSuspensionProjection (parametricUnitaryLoopPullback f U)).toFun
      (y, Suspension.mk t u) =
    (parametricLoopSuspensionProjection U).toFun (f y, Suspension.mk t u)
  simp only [parametricLoopSuspensionProjection, Suspension.liftParam_mk]
  change rotationFamily
    (UnitaryMatrices.toFullProjectionIso (parametricUnitaryLoopPullback f U))
      ((y,u),t) =
    rotationFamily (UnitaryMatrices.toFullProjectionIso U) ((f y,u),t)
  simp only [rotationFamily, ProjectionFamily.reindex_apply, rotationSumFamily,
    UnitaryMatrices.toFullProjectionIso, fullFamily_apply,
    parametricUnitaryLoopPullback, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rfl

variable [CompactSpace X]

/-- The unitary loop at a fixed time of a joint loop homotopy. -/
def parametricUnitaryLoopTimeSlice
    (H : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, UnitaryMatrices N))
    (t : Set.Icc (0 : ℝ) 1) :
    C(X × CircleOne, UnitaryMatrices N) :=
  parametricUnitaryLoopPullback
    ⟨fun x => (x,t), continuous_id.prodMk continuous_const⟩ H

/-- Rebracket a joint sphere-loop projection so time is the final parameter. -/
def parametricLoopSphereTimeRebracket :
    C((X × SphereTwo) × Set.Icc (0 : ℝ) 1,
      (X × Set.Icc (0 : ℝ) 1) × SphereTwo) :=
  ⟨fun p => ((p.1.1,p.2),p.1.2),
    (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd⟩

/-- The actual projection family over the time cylinder. -/
def parametricLoopSphereHomotopyProjection
    (H : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, UnitaryMatrices N)) :
    ProjectionFamily ((X × SphereTwo) × Set.Icc (0 : ℝ) 1) (Fin (N + N)) :=
  (parametricLoopSphereProjection H).pullback parametricLoopSphereTimeRebracket

omit [CompactSpace X] in
/-- Every time slice is the explicit clutch projection of the loop slice. -/
theorem parametricLoopSphereHomotopyProjection_timeSlice
    (H : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, UnitaryMatrices N))
    (t : Set.Icc (0 : ℝ) 1) :
    (parametricLoopSphereHomotopyProjection H).timeSlice t =
      parametricLoopSphereProjection (parametricUnitaryLoopTimeSlice H t) := by
  apply ProjectionFamily.ext
  rintro ⟨x,s⟩
  change parametricLoopSphereProjection H ((x,t),s) =
    parametricLoopSphereProjection (parametricUnitaryLoopTimeSlice H t) (x,s)
  exact (parametricLoopSphereProjection_pullback_apply
    (⟨fun x : X => (x,t), continuous_id.prodMk continuous_const⟩ :
      C(X, X × Set.Icc (0 : ℝ) 1)) H (x,s)).symm

/-- A jointly continuous unitary-loop homotopy preserves the actual finite
clutch projection's K₀ class. -/
theorem parametricLoopSphereProjection_toKZero_homotopy
    (H : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, UnitaryMatrices N)) :
    (parametricLoopSphereProjection
      (parametricUnitaryLoopTimeSlice H
        (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryLoopTimeSlice H
        (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))).toKZero := by
  have h := (parametricLoopSphereHomotopyProjection H).toKZero_timeSlice_zero_eq_one
  rw [parametricLoopSphereHomotopyProjection_timeSlice,
      parametricLoopSphereHomotopyProjection_timeSlice] at h
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

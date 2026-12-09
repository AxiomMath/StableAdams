module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Homotopy
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.PolarNormalization
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adjointed clutch classes along genuine unitary and invertible matrix paths

The normalized hemisphere clutch uses the adjoint full transition. A continuous
unitary homotopy or a polar-normalized invertible matrix homotopy therefore
preserves its actual projection class after the adjoint is taken.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix.Norms.L2Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {N : ℕ}

omit [LocallyCompactSpace X] in
/-- Pointwise adjoint of a joint unitary loop commutes with a fixed time slice. -/
theorem parametricUnitaryAdjointLoop_timeSlice
    (H : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, UnitaryMatrices N))
    (t : Set.Icc (0 : ℝ) 1) :
    parametricUnitaryLoopTimeSlice (parametricUnitaryAdjointLoop H) t =
      parametricUnitaryAdjointLoop (parametricUnitaryLoopTimeSlice H t) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  rfl

variable [CompactSpace X]

/-- A jointly continuous full unitary homotopy preserves the K₀ class of
its actual adjointed hemisphere clutch projection. -/
theorem parametricLoopSphereProjection_adjoint_toKZero_homotopy
    (H : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, UnitaryMatrices N)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice H
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice H
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero := by
  have h := parametricLoopSphereProjection_toKZero_homotopy
    (parametricUnitaryAdjointLoop H)
  rw [parametricUnitaryAdjointLoop_timeSlice,
    parametricUnitaryAdjointLoop_timeSlice] at h
  exact h

/-- Polar-normalizing an invertible matrix path and then adjointing its
unitary loops preserves the genuine parametric clutch projection class. -/
theorem invertibleMatrixLoopSphereProjection_adjoint_toKZero_homotopy
    (A : C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin N) (Fin N) ℂ))
    (hA : ∀ p : (X × Set.Icc (0 : ℝ) 1) × CircleOne, IsUnit (A p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily A hA)
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily A hA)
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero :=
  parametricLoopSphereProjection_adjoint_toKZero_homotopy
    (polarUnitaryMatrixFamily A hA)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

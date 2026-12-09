module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.LinearPencil.RieszAffinePath
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adjointed clutch classes along normalized pencil coefficient paths

The normalized hemisphere clutch uses the adjoint of its unitary transition.
This transports the checked coefficient-path polar homotopy to the correctly
oriented genuine projection-cycle K₀ class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {N : ℕ}

/-- A jointly continuous circle-invertible normalized coefficient path
preserves the K₀ class of its actual adjointed polar clutch projection. -/
theorem normalizedPencilPolarLoop_adjoint_toKZero_homotopy
    (H : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (normalizedPencilPolarLoop
          (normalizedPencilCoefficientTimeSlice H
            (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
          (normalizedPencilCoefficientTimeSlice_isUnit H hH
            (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (normalizedPencilPolarLoop
          (normalizedPencilCoefficientTimeSlice H
            (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
          (normalizedPencilCoefficientTimeSlice_isUnit H hH
            (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))))).toKZero := by
  have h := invertibleMatrixLoopSphereProjection_adjoint_toKZero_homotopy
    (normalizedPencilCircleOneLoopPath H)
    (normalizedPencilCircleOneLoopPath_isUnit H hH)
  rw [normalizedPencilPolarLoopPath_timeSlice H hH,
      normalizedPencilPolarLoopPath_timeSlice H hH] at h
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

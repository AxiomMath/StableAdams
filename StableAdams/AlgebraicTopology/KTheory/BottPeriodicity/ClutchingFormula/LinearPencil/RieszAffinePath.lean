module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.PolarNormalization
public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Analysis.Matrix.RieszProjection.Separation.AffineCoefficient
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.SpectralProjection
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Homotopy
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.OfIdempotent
import StableAdams.Analysis.Matrix.RieszProjection.Separation.SpectralProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nonnormal Riesz affine path as an actual clutch homotopy

The pointwise separation of a normalized matrix pencil from its contour
idempotent is assembled over the full parameter, time and circle product.
Finite polar normalization then compares the endpoint clutch K₀ classes.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] {N : ℕ}

/-- The coefficient path from a normalized matrix to its genuine nonnormal
contour idempotent. -/
def parametricPencilRieszAffineCoefficientPath
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ) := by
  let P := parametricPencilSpectralProjection X A h
  refine ⟨fun p => affineRieszCoefficient (A p.1) (P p.1) p.2.1, ?_⟩
  unfold affineRieszCoefficient
  fun_prop

@[simp] theorem parametricPencilRieszAffineCoefficientPath_zero
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (x : X) :
    parametricPencilRieszAffineCoefficientPath A h
      (x, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) = A x := by
  simp [parametricPencilRieszAffineCoefficientPath,
    affineRieszCoefficient]

@[simp] theorem parametricPencilRieszAffineCoefficientPath_one
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (x : X) :
    parametricPencilRieszAffineCoefficientPath A h
      (x, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
        parametricPencilSpectralProjection X A h x := by
  simp [parametricPencilRieszAffineCoefficientPath,
    affineRieszCoefficient]

/-- Every boundary matrix of the joint Riesz coefficient path is invertible. -/
theorem parametricPencilRieszAffineCoefficientPath_isUnit
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : (X × Set.Icc (0 : ℝ) 1) × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      parametricPencilRieszAffineCoefficientPath A h p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) •
    affineRieszCoefficient (A p.1.1)
      (parametricPencilSpectralProjection X A h p.1.1) p.1.2.1)
  rw [parametricPencilSpectralProjection_apply]
  apply normalizedPencilSpectralProjection_affine_isUnit
    (A p.1.1)
    (by
      intro z hz
      exact h (p.1.1, ⟨z, hz⟩))
    p.1.2 p.2

/-- A continuous normalized pencil loop, reparameterized by the literal
Euclidean one-sphere used in the clutch construction. -/
def normalizedPencilCircleOneLoop
    (A : C(X, Matrix (Fin N) (Fin N) ℂ)) :
    C(X × CircleOne, Matrix (Fin N) (Fin N) ℂ) := by
  let q : C(CircleOne, ℂ) :=
    ⟨fun u => (complexCircleToCircleOne.symm u : Circle),
      continuous_subtype_val.comp complexCircleToCircleOne.symm.continuous⟩
  exact ⟨fun p => 1 + (q p.2 - 1) • A p.1,
    continuous_const.add
      (((q.continuous.comp continuous_snd).sub continuous_const).smul
        (A.continuous.comp continuous_fst))⟩

@[simp] theorem normalizedPencilCircleOneLoop_apply
    (A : C(X, Matrix (Fin N) (Fin N) ℂ)) (p : X × CircleOne) :
    normalizedPencilCircleOneLoop A p =
      1 + (((complexCircleToCircleOne.symm p.2 : Circle) : ℂ) - 1) • A p.1 := rfl

/-- The normalized loop over a time dependent coefficient family. -/
def normalizedPencilCircleOneLoopPath
    (H : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ)) :
    C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin N) (Fin N) ℂ) :=
  normalizedPencilCircleOneLoop H

/-- Pointwise invertibility passes through the complex-circle to literal
one-sphere homeomorphism. -/
theorem normalizedPencilCircleOneLoopPath_isUnit
    (H : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    IsUnit (normalizedPencilCircleOneLoopPath H p) := by
  rw [normalizedPencilCircleOneLoopPath, normalizedPencilCircleOneLoop_apply]
  exact hH (p.1, complexCircleToCircleOne.symm p.2)

/-- The normalized loop of a circle-invertible coefficient is pointwise
invertible on the literal Euclidean one-sphere. -/
theorem normalizedPencilCircleOneLoop_isUnit
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : X × CircleOne) :
    IsUnit (normalizedPencilCircleOneLoop A p) := by
  rw [normalizedPencilCircleOneLoop_apply]
  exact h (p.1, complexCircleToCircleOne.symm p.2)

/-- The polar-normalized actual clutch loop of a normalized pencil. -/
def normalizedPencilPolarLoop
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X × CircleOne, UnitaryMatrices N) :=
  polarUnitaryMatrixFamily (normalizedPencilCircleOneLoop A)
    (normalizedPencilCircleOneLoop_isUnit A h)

/-- A fixed-time coefficient of a jointly continuous matrix family. -/
def normalizedPencilCoefficientTimeSlice
    (H : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ))
    (t : Set.Icc (0 : ℝ) 1) :
    C(X, Matrix (Fin N) (Fin N) ℂ) :=
  ⟨fun x => H (x, t), H.continuous.comp
    (continuous_id.prodMk continuous_const)⟩

/-- Every fixed-time coefficient inherits circle invertibility. -/
theorem normalizedPencilCoefficientTimeSlice_isUnit
    (H : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1))
    (t : Set.Icc (0 : ℝ) 1) (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      normalizedPencilCoefficientTimeSlice H t p.1) :=
  hH ((p.1, t), p.2)

/-- Polar normalization commutes exactly with taking a time slice of the
normalized loop path. -/
theorem normalizedPencilPolarLoopPath_timeSlice
    [LocallyCompactSpace X] [CompactSpace X]
    (H : C(X × Set.Icc (0 : ℝ) 1, Matrix (Fin N) (Fin N) ℂ))
    (hH : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1))
    (t : Set.Icc (0 : ℝ) 1) :
    parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (normalizedPencilCircleOneLoopPath H)
        (normalizedPencilCircleOneLoopPath_isUnit H hH)) t =
      normalizedPencilPolarLoop
        (normalizedPencilCoefficientTimeSlice H t)
        (normalizedPencilCoefficientTimeSlice_isUnit H hH t) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  rfl

/-- The actual contour idempotent has an invertible normalized pencil
at every external parameter and unit-circle point. -/
theorem parametricPencilSpectralProjection_pencilUnit
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      parametricPencilSpectralProjection X A h p.1) :=
  idempotentPencil_isUnit _
    (parametricPencilSpectralProjection_idempotent X A h p.1)
    (p.2 : ℂ) (Circle.coe_ne_zero p.2)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

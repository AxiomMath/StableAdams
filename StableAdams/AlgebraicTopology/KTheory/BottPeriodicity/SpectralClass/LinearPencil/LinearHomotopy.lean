module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Straight-line invariance of finite spectral classes

A direct linear interpolation of normalized matrix coefficients gives equal
finite spectral K₀ classes whenever its whole circle boundary stays
invertible. This is the form needed for block-triangular pencil deformations.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable (X : Type*) [TopologicalSpace X]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The straight-line coefficient path from `A` to `B`. -/
def linearPencilCoefficientHomotopy
    (A B : C(X, Matrix κ κ ℂ)) :
    C(X × Set.Icc (0 : ℝ) 1, Matrix κ κ ℂ) :=
  ⟨fun p => A p.1 + (p.2 : ℝ) • (B p.1 - A p.1), by fun_prop⟩

/-- An invertible straight-line boundary gives equal genuine spectral
projection-cycle classes at its endpoints. -/
theorem parametricPencilSpectralKZero_linearHomotopy [CompactSpace X]
    (A B : C(X, Matrix κ κ ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hB : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • B p.1))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) •
        linearPencilCoefficientHomotopy X A B p.1)) :
    parametricPencilSpectralKZero X A hA =
      parametricPencilSpectralKZero X B hB := by
  let H := linearPencilCoefficientHomotopy X A B
  have hzero : pencilCoefficientTimeSlice H
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = A := by
    ext x
    simp [H, pencilCoefficientTimeSlice, linearPencilCoefficientHomotopy]
  have hone : pencilCoefficientTimeSlice H
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = B := by
    ext x
    simp [H, pencilCoefficientTimeSlice, linearPencilCoefficientHomotopy]
  have hpath : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1) := h
  simpa only [hzero, hone] using
    (parametricPencilSpectralKZero_homotopy (X := X) H hpath)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

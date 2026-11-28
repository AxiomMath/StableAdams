module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of graded polynomial spectral classes

An invertible family of advertised-grade matrix polynomials over a compact
space and a time interval has the same genuine finite spectral K₀ class at
both endpoints. The grade is fixed throughout the homotopy.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- Restrict every coefficient in an advertised-grade polynomial family to
one homotopy time. -/
def gradedMatrixPolynomialTimeSlice
    (a : Fin (d + 1) → C(X × Set.Icc (0 : ℝ) 1, Matrix ι ι ℂ))
    (t : Set.Icc (0 : ℝ) 1) :
    Fin (d + 1) → C(X, Matrix ι ι ℂ) :=
  fun j => pencilCoefficientTimeSlice (a j) t

/-- The graded block-pencil circle boundary remains invertible on every
time slice of an invertible polynomial homotopy. -/
theorem gradedMatrixPolynomialTimeSlice_unit
    (a : Fin (d + 1) → C(X × Set.Icc (0 : ℝ) 1, Matrix ι ι ℂ))
    (ha : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (t : Set.Icc (0 : ℝ) 1) (p : X × Circle) :
    IsUnit (finiteMatrixBlockPencil
      (fun j => gradedMatrixPolynomialTimeSlice X a t j p.1) (p.2 : ℂ)) :=
  ha ((p.1, t), p.2)

/-- Normalizing a graded block pencil commutes with taking any time slice. -/
theorem gradedMatrixBlockPencilNormalizedCoefficient_timeSlice
    (a : Fin (d + 1) → C(X × Set.Icc (0 : ℝ) 1, Matrix ι ι ℂ))
    (ha : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (t : Set.Icc (0 : ℝ) 1) :
    pencilCoefficientTimeSlice
      (gradedMatrixBlockPencilNormalizedCoefficient
        (X × Set.Icc (0 : ℝ) 1) a ha) t =
    gradedMatrixBlockPencilNormalizedCoefficient X
      (gradedMatrixPolynomialTimeSlice X a t)
      (gradedMatrixPolynomialTimeSlice_unit X a ha t) := by
  ext x
  rfl

/-- A homotopy of circle-invertible graded matrix polynomials preserves the
actual finite spectral projection-cycle K₀ class between endpoints. -/
theorem gradedMatrixBlockPencil_spectralKZero_homotopy [CompactSpace X]
    (a : Fin (d + 1) → C(X × Set.Icc (0 : ℝ) 1, Matrix ι ι ℂ))
    (ha : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialTimeSlice X a (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (gradedMatrixPolynomialTimeSlice_unit X a ha
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X
        (gradedMatrixPolynomialTimeSlice X a (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (gradedMatrixPolynomialTimeSlice_unit X a ha
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))) =
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialTimeSlice X a (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (gradedMatrixPolynomialTimeSlice_unit X a ha
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X
        (gradedMatrixPolynomialTimeSlice X a (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (gradedMatrixPolynomialTimeSlice_unit X a ha
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))) := by
  let A := gradedMatrixBlockPencilNormalizedCoefficient
    (X × Set.Icc (0 : ℝ) 1) a ha
  have hA := gradedMatrixBlockPencilNormalizedCoefficient_unit
    (X × Set.Icc (0 : ℝ) 1) a ha
  have h := parametricPencilSpectralKZero_homotopy
    (X := X) A hA
  simpa only [A, gradedMatrixBlockPencilNormalizedCoefficient_timeSlice] using h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

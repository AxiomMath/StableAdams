module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficientwise polynomial homotopies and finite spectral classes

A straight-line path through circle-invertible matrix polynomials of one
advertised grade preserves the genuine spectral K₀ class of their finite
block pencils.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- Interpolate every coefficient of two continuous matrix polynomials with
one advertised grade. -/
def gradedMatrixPolynomialLinearHomotopy
    (a b : Fin (d + 1) → C(X, Matrix ι ι ℂ)) :
    Fin (d + 1) → C(X × Set.Icc (0 : ℝ) 1, Matrix ι ι ℂ) :=
  fun j => ⟨fun p => a j p.1 + (p.2 : ℝ) • (b j p.1 - a j p.1), by fun_prop⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficientwise straight-line polynomial path starts at `a`. -/
theorem gradedMatrixPolynomialLinearHomotopy_zero
    (a b : Fin (d + 1) → C(X, Matrix ι ι ℂ)) :
    gradedMatrixPolynomialTimeSlice X
      (gradedMatrixPolynomialLinearHomotopy X a b)
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = a := by
  funext j
  apply ContinuousMap.ext
  intro x
  change a j x + (0 : ℝ) • (b j x - a j x) = a j x
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficientwise straight-line polynomial path ends at `b`. -/
theorem gradedMatrixPolynomialLinearHomotopy_one
    (a b : Fin (d + 1) → C(X, Matrix ι ι ℂ)) :
    gradedMatrixPolynomialTimeSlice X
      (gradedMatrixPolynomialLinearHomotopy X a b)
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = b := by
  funext j
  apply ContinuousMap.ext
  intro x
  change a j x + (1 : ℝ) • (b j x - a j x) = b j x
  module

/-- Invertibility of every interpolating polynomial on the circle implies
equality of the actual finite spectral K₀ classes of the two graded block
pencils. -/
theorem gradedMatrixBlockPencil_spectralKZero_linearHomotopy [CompactSpace X]
    (a b : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (hb : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => b j p.1) (p.2 : ℂ)))
    (h : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (finiteMatrixPolynomialEval
        (fun j => gradedMatrixPolynomialLinearHomotopy X a b j p.1) (p.2 : ℂ))) :
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X a ha)
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha) =
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X b hb)
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X b hb) := by
  let H := gradedMatrixPolynomialLinearHomotopy X a b
  have hblock : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => H j p.1) (p.2 : ℂ)) := by
    intro p
    exact (finiteMatrixBlockPencil_isUnit_iff
      (fun j => H j p.1) (p.2 : ℂ)).2 (h p)
  have hzero : gradedMatrixPolynomialTimeSlice X H
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = a :=
    gradedMatrixPolynomialLinearHomotopy_zero X a b
  have hone : gradedMatrixPolynomialTimeSlice X H
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = b :=
    gradedMatrixPolynomialLinearHomotopy_one X a b
  have hclass := gradedMatrixBlockPencil_spectralKZero_homotopy X H hblock
  simpa only [hzero, hone] using hclass

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

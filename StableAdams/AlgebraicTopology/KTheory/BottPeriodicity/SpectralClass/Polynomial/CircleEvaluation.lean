module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppDegreeIndependence
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppLinearHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectral class invariance under exact graded circle evaluation

Two continuous advertised-grade matrix polynomials with identical circle
values have the same genuine finite Riesz K₀ class. The coefficientwise
straight line evaluates to that one invertible circle family.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- Equal circle evaluations at one advertised grade have equal genuine
Riesz spectral K₀ classes. -/
theorem gradedMatrixBlockPencilSpectralKZero_eq_of_circleEval_eq
    (a b : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (hb : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => b j p.1) (p.2 : ℂ)))
    (h : ∀ p : X × Circle,
      finiteMatrixPolynomialEval (fun j => a j p.1) (p.2 : ℂ) =
        finiteMatrixPolynomialEval (fun j => b j p.1) (p.2 : ℂ)) :
    gradedMatrixBlockPencilSpectralKZero X a ha =
      gradedMatrixBlockPencilSpectralKZero X b hb := by
  change parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X a ha)
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha) =
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X b hb)
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X b hb)
  apply gradedMatrixBlockPencil_spectralKZero_linearHomotopy X a b ha hb
  intro p
  rw [finiteMatrixPolynomialEval_linearHomotopy X a b p.1.1 p.1.2 (p.2 : ℂ)]
  rw [h (p.1.1, p.2)]
  simp only [sub_self, smul_zero, add_zero]
  exact (finiteMatrixBlockPencil_isUnit_iff
    (fun j => b j p.1.1) (p.2 : ℂ)).mp (hb (p.1.1, p.2))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

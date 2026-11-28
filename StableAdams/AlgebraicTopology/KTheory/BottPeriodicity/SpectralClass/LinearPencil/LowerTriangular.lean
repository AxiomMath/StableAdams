module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.LinearHomotopy
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.TriangularCoefficient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Removing a lower block of a normalized spectral pencil

For a continuous lower block-triangular coefficient family, invertibility of
both diagonal circle pencils keeps the whole boundary invertible as the lower
block is scaled to zero. The genuine finite spectral K₀ class is therefore
unchanged over a compact parameter space.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable (X : Type*) [TopologicalSpace X]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Continuous assembly of a lower block-triangular coefficient family. -/
def lowerTriangularCoefficientFamily
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix κ ι ℂ))
    (C : C(X, Matrix κ κ ℂ)) :
    C(X, Matrix (Sum ι κ) (Sum ι κ) ℂ) :=
  ⟨fun x => Matrix.fromBlocks (A x) 0 (B x) (C x), by
    refine continuous_matrix fun i j => ?_
    cases i with
    | inl i =>
        cases j with
        | inl j => simpa using A.continuous.matrix_elem i j
        | inr j => exact continuous_const
    | inr i =>
        cases j with
        | inl j => simpa using B.continuous.matrix_elem i j
        | inr j => simpa using C.continuous.matrix_elem i j⟩

/-- Boundary invertibility of a lower triangular family depends only on
its two diagonal coefficient families. -/
theorem lowerTriangularCoefficientFamily_unit
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix κ ι ℂ))
    (C : C(X, Matrix κ κ ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      lowerTriangularCoefficientFamily X A B C p.1) :=
  (normalizedPencil_fromBlocks_zero₁₂_isUnit_iff
    (A p.1) (B p.1) (C p.1) (p.2 : ℂ)).2 ⟨hA p, hC p⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The straight-line path from the diagonal family to the full lower
triangular family scales precisely the lower-left block. -/
theorem lowerTriangularCoefficientFamily_linearHomotopy_apply
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix κ ι ℂ))
    (C : C(X, Matrix κ κ ℂ))
    (p : X × Set.Icc (0 : ℝ) 1) :
    linearPencilCoefficientHomotopy X
      (lowerTriangularCoefficientFamily X A 0 C)
      (lowerTriangularCoefficientFamily X A B C) p =
      Matrix.fromBlocks (A p.1) 0 ((p.2 : ℝ) • B p.1) (C p.1) := by
  ext i j
  cases i with
  | inl i =>
      cases j with
      | inl j => simp [linearPencilCoefficientHomotopy,
          lowerTriangularCoefficientFamily]
      | inr j => simp [linearPencilCoefficientHomotopy,
          lowerTriangularCoefficientFamily]
  | inr i =>
      cases j with
      | inl j => simp [linearPencilCoefficientHomotopy,
          lowerTriangularCoefficientFamily]
      | inr j => simp [linearPencilCoefficientHomotopy,
          lowerTriangularCoefficientFamily]

/-- Scaling away the lower-left block does not change the genuine finite
spectral projection-cycle class. -/
theorem parametricPencilSpectralKZero_lowerTriangular_eq_diagonal
    [CompactSpace X]
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix κ ι ℂ))
    (C : C(X, Matrix κ κ ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1)) :
    parametricPencilSpectralKZero X
      (lowerTriangularCoefficientFamily X A B C)
      (lowerTriangularCoefficientFamily_unit X A B C hA hC) =
    parametricPencilSpectralKZero X
      (lowerTriangularCoefficientFamily X A 0 C)
      (lowerTriangularCoefficientFamily_unit X A 0 C hA hC) := by
  symm
  apply parametricPencilSpectralKZero_linearHomotopy X
    (lowerTriangularCoefficientFamily X A 0 C)
    (lowerTriangularCoefficientFamily X A B C)
    (lowerTriangularCoefficientFamily_unit X A 0 C hA hC)
    (lowerTriangularCoefficientFamily_unit X A B C hA hC)
  intro p
  rw [lowerTriangularCoefficientFamily_linearHomotopy_apply]
  exact normalizedPencil_fromBlocks_scaled_isUnit
    (A p.1.1) (B p.1.1) (C p.1.1) (p.2 : ℂ) (p.1.2 : ℝ)
    (hA (p.1.1, p.2)) (hC (p.1.1, p.2))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

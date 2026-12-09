module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.LinearHomotopy
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Removing an upper block of a normalized spectral pencil

For a continuous upper triangular normalized coefficient family, boundary
invertibility depends only on the two diagonal families. Scaling the upper
block to zero preserves the genuine finite spectral projection-cycle class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable (X : Type*) [TopologicalSpace X]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Continuous assembly of an upper block triangular coefficient family. -/
def upperTriangularCoefficientFamily
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix ι κ ℂ))
    (C : C(X, Matrix κ κ ℂ)) :
    C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
  ⟨fun x => Matrix.fromBlocks (A x) (B x) 0 (C x), by
    refine continuous_matrix fun i j => ?_
    cases i with
    | inl i =>
        cases j with
        | inl j => simpa using A.continuous.matrix_elem i j
        | inr j => simpa using B.continuous.matrix_elem i j
    | inr i =>
        cases j with
        | inl j => exact continuous_const
        | inr j => simpa using C.continuous.matrix_elem i j⟩

/-- The normalized boundary of an upper triangular family is invertible
when both diagonal boundaries are invertible. -/
theorem upperTriangularCoefficientFamily_unit
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix ι κ ℂ))
    (C : C(X, Matrix κ κ ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      upperTriangularCoefficientFamily X A B C p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) •
    Matrix.fromBlocks (A p.1) (B p.1) 0 (C p.1))
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp only [zero_add, smul_zero]
  exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA p, hC p⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The straight line between diagonal and upper triangular coefficient
families scales only the upper-right block. -/
theorem upperTriangularCoefficientFamily_linearHomotopy_apply
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix ι κ ℂ))
    (C : C(X, Matrix κ κ ℂ))
    (p : X × Set.Icc (0 : ℝ) 1) :
    linearPencilCoefficientHomotopy X
      (upperTriangularCoefficientFamily X A 0 C)
      (upperTriangularCoefficientFamily X A B C) p =
      Matrix.fromBlocks (A p.1) ((p.2 : ℝ) • B p.1) 0 (C p.1) := by
  ext i j
  cases i with
  | inl i =>
      cases j with
      | inl j => simp [linearPencilCoefficientHomotopy,
          upperTriangularCoefficientFamily]
      | inr j => simp [linearPencilCoefficientHomotopy,
          upperTriangularCoefficientFamily]
  | inr i =>
      cases j with
      | inl j => simp [linearPencilCoefficientHomotopy,
          upperTriangularCoefficientFamily]
      | inr j => simp [linearPencilCoefficientHomotopy,
          upperTriangularCoefficientFamily]

/-- Scaling away the upper-right block preserves the genuine finite
spectral projection-cycle class on a compact base. -/
theorem parametricPencilSpectralKZero_upperTriangular_eq_diagonal
    [CompactSpace X]
    (A : C(X, Matrix ι ι ℂ)) (B : C(X, Matrix ι κ ℂ))
    (C : C(X, Matrix κ κ ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1)) :
    parametricPencilSpectralKZero X
      (upperTriangularCoefficientFamily X A B C)
      (upperTriangularCoefficientFamily_unit X A B C hA hC) =
    parametricPencilSpectralKZero X
      (upperTriangularCoefficientFamily X A 0 C)
      (upperTriangularCoefficientFamily_unit X A 0 C hA hC) := by
  symm
  apply parametricPencilSpectralKZero_linearHomotopy X
    (upperTriangularCoefficientFamily X A 0 C)
    (upperTriangularCoefficientFamily X A B C)
    (upperTriangularCoefficientFamily_unit X A 0 C hA hC)
    (upperTriangularCoefficientFamily_unit X A B C hA hC)
  intro p
  rw [upperTriangularCoefficientFamily_linearHomotopy_apply]
  change IsUnit (1 + ((p.2 : ℂ) - 1) •
    Matrix.fromBlocks (A p.1.1) ((p.1.2 : ℝ) • B p.1.1) 0 (C p.1.1))
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp only [zero_add, smul_zero]
  exact Matrix.isUnit_fromBlocks_zero₂₁.mpr
    ⟨hA (p.1.1, p.2), hC (p.1.1, p.2)⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

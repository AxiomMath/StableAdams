module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Projection
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Additivity of the finite nonnormal spectral K₀ class

The genuine Riesz contour, Hermitian orthogonalization, and finite
projection-cycle class all split under canonical diagonal block sums.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {m n : ℕ}

/-- Continuous diagonal block assembly on two finite coefficient families. -/
def diagonalCoefficientFamily
    (A : C(X, Matrix (Fin m) (Fin m) ℂ))
    (B : C(X, Matrix (Fin n) (Fin n) ℂ)) :
    C(X, Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  ⟨fun x => blockSum (A x) (B x), by
    apply continuous_matrix
    intro i j
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    cases u with
    | inl u =>
        cases v with
        | inl v =>
            simpa [blockSum, Matrix.reindex_apply] using
              A.continuous.matrix_elem u v
        | inr v =>
            simpa [blockSum, Matrix.reindex_apply] using
              (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
    | inr u =>
        cases v with
        | inl v =>
            simpa [blockSum, Matrix.reindex_apply] using
              (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
        | inr v =>
            simpa [blockSum, Matrix.reindex_apply] using
              B.continuous.matrix_elem u v⟩

/-- Boundary invertibility for a diagonal coefficient family follows from
boundary invertibility of both summands. -/
theorem diagonalCoefficientFamily_unit
    (A : C(X, Matrix (Fin m) (Fin m) ℂ))
    (B : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hB : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • B p.1))
    (p : X × Circle) :
    IsUnit (1 + ((p.2 : ℂ) - 1) •
      diagonalCoefficientFamily X A B p.1) := by
  change IsUnit (1 + ((p.2 : ℂ) - 1) • blockSum (A p.1) (B p.1))
  rw [normalizedPencil_blockSum]
  exact (blockSum_isUnit_iff _ _).2 ⟨hA p, hB p⟩

/-- The continuous genuine Riesz projection family of a diagonal block
pencil is the pointwise diagonal sum of the two Riesz families. -/
theorem parametricPencilSpectralProjection_diagonal
    (A : C(X, Matrix (Fin m) (Fin m) ℂ))
    (B : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hB : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • B p.1)) :
    parametricPencilSpectralProjection X (diagonalCoefficientFamily X A B)
      (diagonalCoefficientFamily_unit X A B hA hB) =
        diagonalCoefficientFamily X
          (parametricPencilSpectralProjection X A hA)
          (parametricPencilSpectralProjection X B hB) := by
  apply ContinuousMap.ext
  intro x
  rw [parametricPencilSpectralProjection_apply]
  change normalizedPencilSpectralProjection (blockSum (A x) (B x)) =
    blockSum (parametricPencilSpectralProjection X A hA x)
      (parametricPencilSpectralProjection X B hB x)
  rw [parametricPencilSpectralProjection_apply,
    parametricPencilSpectralProjection_apply]
  exact normalizedPencilSpectralProjection_blockSum (A x) (B x)
    (fun z hz => hA (x, ⟨z, hz⟩))
    (fun z hz => hB (x, ⟨z, hz⟩))

private theorem projectionFamily_blockDirectSum_apply
    (P : ProjectionFamily X (Fin m))
    (Q : ProjectionFamily X (Fin n)) (x : X) :
    (P.blockDirectSum Q) x = blockSum (P x) (Q x) := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [ProjectionFamily.blockDirectSum, blockSum, Matrix.reindex_apply]

/-- Hermitian orthogonalization of a genuine diagonal Riesz family is the
finite direct sum of the two Hermitian spectral projection families. -/
theorem parametricPencilOrthogonalizedProjectionFamily_diagonal
    (A : C(X, Matrix (Fin m) (Fin m) ℂ))
    (B : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hB : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • B p.1)) :
    parametricPencilOrthogonalizedProjectionFamily X
      (diagonalCoefficientFamily X A B)
      (diagonalCoefficientFamily_unit X A B hA hB) =
        (parametricPencilOrthogonalizedProjectionFamily X A hA).blockDirectSum
          (parametricPencilOrthogonalizedProjectionFamily X B hB) := by
  apply ProjectionFamily.ext
  intro x
  change orthogonalizedIdempotent
      (parametricPencilSpectralProjection X
        (diagonalCoefficientFamily X A B)
        (diagonalCoefficientFamily_unit X A B hA hB) x) =
    (parametricPencilOrthogonalizedProjectionFamily X A hA).blockDirectSum
      (parametricPencilOrthogonalizedProjectionFamily X B hB) x
  rw [parametricPencilSpectralProjection_diagonal]
  rw [projectionFamily_blockDirectSum_apply]
  change orthogonalizedIdempotent
      (blockSum (parametricPencilSpectralProjection X A hA x)
        (parametricPencilSpectralProjection X B hB x)) =
    blockSum (orthogonalizedIdempotent
      (parametricPencilSpectralProjection X A hA x))
      (orthogonalizedIdempotent
        (parametricPencilSpectralProjection X B hB x))
  exact orthogonalizedIdempotent_blockSum _ _

/-- The spectral K₀ construction only relabels the finite axes of its
Hermitian spectral projection family. -/
theorem parametricPencilSpectralKZero_eq_orthogonalizedFamily_toKZero
    {k : ℕ}
    (A : C(X, Matrix (Fin k) (Fin k) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    parametricPencilSpectralKZero X A h =
      (parametricPencilOrthogonalizedProjectionFamily X A h).toKZero := by
  change (Cofiber.ProjectionFamily.reindex
      (parametricPencilOrthogonalizedProjectionFamily X A h)
      (Fintype.equivFin (Fin k)).symm).toKZero =
    (parametricPencilOrthogonalizedProjectionFamily X A h).toKZero
  exact (ProjectionFamily.toKZero_reindex_fin
    (parametricPencilOrthogonalizedProjectionFamily X A h)
    (Fintype.equivFin (Fin k)).symm).symm

/-- The genuine finite nonnormal spectral K₀ class is additive under a
canonical diagonal sum of continuous normalized pencil coefficients. -/
theorem parametricPencilSpectralKZero_diagonal
    (A : C(X, Matrix (Fin m) (Fin m) ℂ))
    (B : C(X, Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hB : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • B p.1)) :
    parametricPencilSpectralKZero X (diagonalCoefficientFamily X A B)
      (diagonalCoefficientFamily_unit X A B hA hB) =
        parametricPencilSpectralKZero X A hA +
          parametricPencilSpectralKZero X B hB := by
  calc
    parametricPencilSpectralKZero X (diagonalCoefficientFamily X A B)
        (diagonalCoefficientFamily_unit X A B hA hB) =
        (parametricPencilOrthogonalizedProjectionFamily X
          (diagonalCoefficientFamily X A B)
          (diagonalCoefficientFamily_unit X A B hA hB)).toKZero :=
      parametricPencilSpectralKZero_eq_orthogonalizedFamily_toKZero X _ _
    _ = ((parametricPencilOrthogonalizedProjectionFamily X A hA).blockDirectSum
          (parametricPencilOrthogonalizedProjectionFamily X B hB)).toKZero := by
      rw [parametricPencilOrthogonalizedProjectionFamily_diagonal X A B hA hB]
    _ = (parametricPencilOrthogonalizedProjectionFamily X A hA).toKZero +
          (parametricPencilOrthogonalizedProjectionFamily X B hB).toKZero :=
      ProjectionFamily.toKZero_blockDirectSum _ _
    _ = parametricPencilSpectralKZero X A hA +
          parametricPencilSpectralKZero X B hB := by
      rw [parametricPencilSpectralKZero_eq_orthogonalizedFamily_toKZero X A hA,
        parametricPencilSpectralKZero_eq_orthogonalizedFamily_toKZero X B hB]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

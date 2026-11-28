module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Reindex
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.LowerTriangular
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.UpperTriangular
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite spectral K₀ laws for triangular normalized coefficients

Finite reindexing identifies the diagonal of a sum-indexed coefficient with
an ordinary `Fin`-indexed block sum. The genuine contour spectral class then
splits by diagonal additivity. Straight-line triangular homotopies remove
off-diagonal blocks without changing this class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- Identify a sum of arbitrary finite index types with the sum of their
canonical finite sizes. -/
def finiteSumBlockEquiv :
    (α ⊕ β) ≃ Fin (Fintype.card α + Fintype.card β) :=
  (Equiv.sumCongr (Fintype.equivFin α) (Fintype.equivFin β)).trans
    finSumFinEquiv

omit [DecidableEq α] [DecidableEq β] in
/-- The diagonal coefficient on a sum-index type becomes the canonical
finite block sum after simultaneous reindexing. -/
theorem reindexed_lowerTriangular_diagonal
    (A : C(X, Matrix α α ℂ)) (C : C(X, Matrix β β ℂ)) :
    reindexedCoefficientFamily X (finiteSumBlockEquiv (α := α) (β := β))
      (lowerTriangularCoefficientFamily X A 0 C) =
    diagonalCoefficientFamily X
      (reindexedCoefficientFamily X (Fintype.equivFin α) A)
      (reindexedCoefficientFamily X (Fintype.equivFin β) C) := by
  apply ContinuousMap.ext
  intro x
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [finiteSumBlockEquiv, reindexedCoefficientFamily,
      lowerTriangularCoefficientFamily, diagonalCoefficientFamily,
      blockSum, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- The spectral class of a diagonal coefficient on arbitrary finite
indices is the sum of the classes of its two diagonal coefficients. -/
theorem parametricPencilSpectralKZero_sumDiagonal
    (A : C(X, Matrix α α ℂ)) (C : C(X, Matrix β β ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1)) :
    parametricPencilSpectralKZero X
      (lowerTriangularCoefficientFamily X A 0 C)
      (lowerTriangularCoefficientFamily_unit X A 0 C hA hC) =
    parametricPencilSpectralKZero X A hA +
      parametricPencilSpectralKZero X C hC := by
  let e : (α ⊕ β) ≃ Fin (Fintype.card α + Fintype.card β) :=
    finiteSumBlockEquiv (α := α) (β := β)
  let A' := reindexedCoefficientFamily X (Fintype.equivFin α) A
  let C' := reindexedCoefficientFamily X (Fintype.equivFin β) C
  let hA' := reindexedCoefficientFamily_unit X (Fintype.equivFin α) A hA
  let hC' := reindexedCoefficientFamily_unit X (Fintype.equivFin β) C hC
  calc
    parametricPencilSpectralKZero X
        (lowerTriangularCoefficientFamily X A 0 C)
        (lowerTriangularCoefficientFamily_unit X A 0 C hA hC) =
      parametricPencilSpectralKZero X
        (reindexedCoefficientFamily X e
          (lowerTriangularCoefficientFamily X A 0 C))
        (reindexedCoefficientFamily_unit X e
          (lowerTriangularCoefficientFamily X A 0 C)
          (lowerTriangularCoefficientFamily_unit X A 0 C hA hC)) :=
        (parametricPencilSpectralKZero_reindexed X e _ _).symm
    _ = parametricPencilSpectralKZero X
          (diagonalCoefficientFamily X A' C')
          (diagonalCoefficientFamily_unit X A' C' hA' hC') := by
        congr 1
        exact reindexed_lowerTriangular_diagonal X A C
    _ = parametricPencilSpectralKZero X A' hA' +
          parametricPencilSpectralKZero X C' hC' :=
        parametricPencilSpectralKZero_diagonal X A' C' hA' hC'
    _ = parametricPencilSpectralKZero X A hA +
          parametricPencilSpectralKZero X C hC := by
        rw [parametricPencilSpectralKZero_reindexed X
          (Fintype.equivFin α) A hA,
          parametricPencilSpectralKZero_reindexed X
            (Fintype.equivFin β) C hC]

/-- The genuine finite spectral class of a lower triangular normalized
coefficient is the sum of the two diagonal spectral classes. -/
theorem parametricPencilSpectralKZero_lowerTriangular [CompactSpace X]
    (A : C(X, Matrix α α ℂ)) (B : C(X, Matrix β α ℂ))
    (C : C(X, Matrix β β ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1)) :
    parametricPencilSpectralKZero X
      (lowerTriangularCoefficientFamily X A B C)
      (lowerTriangularCoefficientFamily_unit X A B C hA hC) =
    parametricPencilSpectralKZero X A hA +
      parametricPencilSpectralKZero X C hC := by
  rw [parametricPencilSpectralKZero_lowerTriangular_eq_diagonal X A B C hA hC]
  exact parametricPencilSpectralKZero_sumDiagonal X A C hA hC

/-- The genuine finite spectral class of an upper triangular normalized
coefficient is the sum of the two diagonal spectral classes. -/
theorem parametricPencilSpectralKZero_upperTriangular [CompactSpace X]
    (A : C(X, Matrix α α ℂ)) (B : C(X, Matrix α β ℂ))
    (C : C(X, Matrix β β ℂ))
    (hA : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (hC : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • C p.1)) :
    parametricPencilSpectralKZero X
      (upperTriangularCoefficientFamily X A B C)
      (upperTriangularCoefficientFamily_unit X A B C hA hC) =
    parametricPencilSpectralKZero X A hA +
      parametricPencilSpectralKZero X C hC := by
  rw [parametricPencilSpectralKZero_upperTriangular_eq_diagonal X A B C hA hC]
  change parametricPencilSpectralKZero X
    (lowerTriangularCoefficientFamily X A 0 C)
    (lowerTriangularCoefficientFamily_unit X A 0 C hA hC) = _
  exact parametricPencilSpectralKZero_sumDiagonal X A C hA hC

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

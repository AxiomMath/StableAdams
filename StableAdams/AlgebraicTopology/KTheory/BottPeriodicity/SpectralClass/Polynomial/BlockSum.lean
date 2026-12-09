module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.DiagonalSumCoefficients
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.FinsuppDegreeIndependence
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.BlockSum
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Reindex
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.LowerTriangular
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.DiagonalSum
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.BlockDiagonal
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Reindex
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Triangular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Diagonal additivity of a graded polynomial spectral class

The degree axis of a polynomial matrix block pencil distributes across a
finite diagonal sum. Both affine coefficients and their continuous normalized
family then split, so the genuine Riesz spectral K₀ class is additive.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {d m n : ℕ}

/-- Coefficientwise diagonal sum of two continuous advertised-grade matrix
polynomials. -/
def gradedMatrixPolynomialBlockSum
    (a : Fin (d + 1) → C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : Fin (d + 1) → C(X, Matrix (Fin n) (Fin n) ℂ)) :
    Fin (d + 1) → C(X, Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  fun j => diagonalCoefficientFamily X (a j) (b j)

/-- Both polynomial block pencils being invertible on the circle makes their
coefficientwise diagonal polynomial block pencil invertible there. -/
theorem gradedMatrixPolynomialBlockSum_unit
    (a : Fin (d + 1) → C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : Fin (d + 1) → C(X, Matrix (Fin n) (Fin n) ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (hb : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => b j p.1) (p.2 : ℂ)))
    (p : X × Circle) :
    IsUnit (finiteMatrixBlockPencil
      (fun j => gradedMatrixPolynomialBlockSum X a b j p.1) (p.2 : ℂ)) := by
  change IsUnit (finiteMatrixBlockPencil
    (fun j => blockSum (a j p.1) (b j p.1)) (p.2 : ℂ))
  let e := blockPencilSumIndex d m n
  have h : IsUnit ((finiteMatrixBlockPencil
      (fun j => blockSum (a j p.1) (b j p.1)) (p.2 : ℂ)).submatrix e e) := by
    rw [finiteMatrixBlockPencil_diagonal_shuffle]
    exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨ha p, hb p⟩
  exact (Matrix.isUnit_submatrix_equiv e e).mp h

/-- After degree-axis distribution, the continuous normalized coefficient
of a coefficientwise diagonal polynomial is the diagonal sum of the two
individual normalized coefficients. -/
theorem gradedMatrixBlockPencilNormalizedCoefficient_diagonal_reindexed
    (a : Fin (d + 1) → C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : Fin (d + 1) → C(X, Matrix (Fin n) (Fin n) ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (hb : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => b j p.1) (p.2 : ℂ))) :
    reindexedCoefficientFamily X (blockPencilCoefficientIndex d m n).symm
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialBlockSum X a b)
        (gradedMatrixPolynomialBlockSum_unit X a b ha hb)) =
    lowerTriangularCoefficientFamily X
      (gradedMatrixBlockPencilNormalizedCoefficient X a ha) 0
      (gradedMatrixBlockPencilNormalizedCoefficient X b hb) := by
  apply ContinuousMap.ext
  intro x
  let e := blockPencilCoefficientIndex d m n
  let La := finiteMatrixBlockPencilLeading d (Fin m)
  let Lb := finiteMatrixBlockPencilLeading d (Fin n)
  let L := finiteMatrixBlockPencilLeading d (Fin (m + n))
  let Ka := finiteMatrixBlockPencilConstant (fun j => a j x)
  let Kb := finiteMatrixBlockPencilConstant (fun j => b j x)
  let K := finiteMatrixBlockPencilConstant
    (fun j => blockSum (a j x) (b j x))
  have hL : Matrix.reindex e.symm e.symm L =
      Matrix.fromBlocks La 0 0 Lb := by
    exact finiteMatrixBlockPencilLeading_diagonal_shuffle
  have hK : Matrix.reindex e.symm e.symm K =
      Matrix.fromBlocks Ka 0 0 Kb := by
    exact finiteMatrixBlockPencilConstant_diagonal_shuffle
      (fun j => a j x) (fun j => b j x)
  change Matrix.reindex e.symm e.symm (normalizedPencilCoefficient L K) =
    Matrix.fromBlocks (normalizedPencilCoefficient La Ka) 0 0
      (normalizedPencilCoefficient Lb Kb)
  calc
    Matrix.reindex e.symm e.symm (normalizedPencilCoefficient L K) =
        normalizedPencilCoefficient (Matrix.reindex e.symm e.symm L)
          (Matrix.reindex e.symm e.symm K) :=
      (normalizedPencilCoefficient_reindex e.symm e.symm L K).symm
    _ = normalizedPencilCoefficient (Matrix.fromBlocks La 0 0 Lb)
          (Matrix.fromBlocks Ka 0 0 Kb) := by rw [hL, hK]
    _ = Matrix.fromBlocks (normalizedPencilCoefficient La Ka) 0 0
          (normalizedPencilCoefficient Lb Kb) := by
      exact normalizedPencilCoefficient_fromBlocks_diagonal La Ka Lb Kb
        (gradedMatrixBlockPencil_basepoint_unit X a ha x)
        (gradedMatrixBlockPencil_basepoint_unit X b hb x)

/-- The genuine finite Riesz spectral K₀ class of an advertised-grade
coefficientwise diagonal polynomial is the sum of the two classes. -/
theorem gradedMatrixBlockPencilSpectralKZero_diagonal [CompactSpace X]
    (a : Fin (d + 1) → C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : Fin (d + 1) → C(X, Matrix (Fin n) (Fin n) ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ)))
    (hb : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => b j p.1) (p.2 : ℂ))) :
    gradedMatrixBlockPencilSpectralKZero X
      (gradedMatrixPolynomialBlockSum X a b)
      (gradedMatrixPolynomialBlockSum_unit X a b ha hb) =
    gradedMatrixBlockPencilSpectralKZero X a ha +
      gradedMatrixBlockPencilSpectralKZero X b hb := by
  let c := gradedMatrixPolynomialBlockSum X a b
  let hc := gradedMatrixPolynomialBlockSum_unit X a b ha hb
  let C := gradedMatrixBlockPencilNormalizedCoefficient X c hc
  let A := gradedMatrixBlockPencilNormalizedCoefficient X a ha
  let B := gradedMatrixBlockPencilNormalizedCoefficient X b hb
  let hC := gradedMatrixBlockPencilNormalizedCoefficient_unit X c hc
  let hA := gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha
  let hB := gradedMatrixBlockPencilNormalizedCoefficient_unit X b hb
  let e := (blockPencilCoefficientIndex d m n).symm
  change parametricPencilSpectralKZero X C hC =
    parametricPencilSpectralKZero X A hA +
      parametricPencilSpectralKZero X B hB
  calc
    parametricPencilSpectralKZero X C hC =
        parametricPencilSpectralKZero X (reindexedCoefficientFamily X e C)
          (reindexedCoefficientFamily_unit X e C hC) :=
      (parametricPencilSpectralKZero_reindexed X e C hC).symm
    _ = parametricPencilSpectralKZero X
          (lowerTriangularCoefficientFamily X A 0 B)
          (lowerTriangularCoefficientFamily_unit X A 0 B hA hB) := by
      congr 1
      exact gradedMatrixBlockPencilNormalizedCoefficient_diagonal_reindexed
        X a b ha hb
    _ = parametricPencilSpectralKZero X A hA +
          parametricPencilSpectralKZero X B hB :=
      parametricPencilSpectralKZero_sumDiagonal X A B hA hB

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

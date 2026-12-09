module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.PadShiftCoefficient
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Triangular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Genuine spectral K₀ classes of literal graded pencil pad and shift

Appending a zero coefficient increases the advertised polynomial grade but
leaves the finite spectral projection-cycle class unchanged. Multiplying the
polynomial by `z` adds the full finite trivial class of the coefficient index.
These are class equalities for the actual enlarged block pencils.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- Literal advertised-grade zero padding preserves the genuine finite
spectral K₀ class of a continuous matrix polynomial block pencil. -/
theorem gradedMatrixBlockPencil_pad_spectralKZero
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha))
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X
        (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha)) =
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X a ha)
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha) := by
  let N := gradedMatrixBlockPencilNormalizedCoefficient X a ha
  let B := gradedPaddingOffDiagonal X N
  let Z := constantZeroCoefficient X ι
  let hN := gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha
  let hZ := constantZeroCoefficient_unit X ι
  let hT := lowerTriangularCoefficientFamily_unit X N B Z hN hZ
  have heq :
      gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha) =
      reindexedCoefficientFamily X (paddedBlockIndexEquiv d ι)
        (lowerTriangularCoefficientFamily X N B Z) :=
    gradedMatrixBlockPencil_pad_normalized_family X a ha
  calc
    parametricPencilSpectralKZero X
        (gradedMatrixBlockPencilNormalizedCoefficient X
          (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha))
        (gradedMatrixBlockPencilNormalizedCoefficient_unit X
          (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha)) =
      parametricPencilSpectralKZero X
        (reindexedCoefficientFamily X (paddedBlockIndexEquiv d ι)
          (lowerTriangularCoefficientFamily X N B Z))
        (reindexedCoefficientFamily_unit X (paddedBlockIndexEquiv d ι)
          (lowerTriangularCoefficientFamily X N B Z) hT) := by
        congr 1
    _ = parametricPencilSpectralKZero X
          (lowerTriangularCoefficientFamily X N B Z) hT :=
        parametricPencilSpectralKZero_reindexed X
          (paddedBlockIndexEquiv d ι) _ hT
    _ = parametricPencilSpectralKZero X N hN +
          parametricPencilSpectralKZero X Z hZ :=
        parametricPencilSpectralKZero_lowerTriangular X N B Z hN hZ
    _ = parametricPencilSpectralKZero X N hN := by
        rw [parametricPencilSpectralKZero_constantZero, add_zero]

/-- Literal multiplication by `z` adds the genuine full finite trivial
projection-cycle class to the spectral K₀ class of a graded pencil. -/
theorem gradedMatrixBlockPencil_shift_spectralKZero
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    parametricPencilSpectralKZero X
      (gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialShift X a) (gradedMatrixPolynomialShift_unit X a ha))
      (gradedMatrixBlockPencilNormalizedCoefficient_unit X
        (gradedMatrixPolynomialShift X a) (gradedMatrixPolynomialShift_unit X a ha)) =
    (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero +
      parametricPencilSpectralKZero X
        (gradedMatrixBlockPencilNormalizedCoefficient X a ha)
        (gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha) := by
  let N := gradedMatrixBlockPencilNormalizedCoefficient X a ha
  let B := gradedShiftOffDiagonal X N
  let O := constantOneCoefficient X ι
  let hN := gradedMatrixBlockPencilNormalizedCoefficient_unit X a ha
  let hO := constantOneCoefficient_unit X ι
  let hT := upperTriangularCoefficientFamily_unit X O B N hO hN
  have heq :
      gradedMatrixBlockPencilNormalizedCoefficient X
        (gradedMatrixPolynomialShift X a) (gradedMatrixPolynomialShift_unit X a ha) =
      reindexedCoefficientFamily X (shiftedBlockColumnEquiv d ι)
        (upperTriangularCoefficientFamily X O B N) :=
    gradedMatrixBlockPencil_shift_normalized_family X a ha
  calc
    parametricPencilSpectralKZero X
        (gradedMatrixBlockPencilNormalizedCoefficient X
          (gradedMatrixPolynomialShift X a) (gradedMatrixPolynomialShift_unit X a ha))
        (gradedMatrixBlockPencilNormalizedCoefficient_unit X
          (gradedMatrixPolynomialShift X a) (gradedMatrixPolynomialShift_unit X a ha)) =
      parametricPencilSpectralKZero X
        (reindexedCoefficientFamily X (shiftedBlockColumnEquiv d ι)
          (upperTriangularCoefficientFamily X O B N))
        (reindexedCoefficientFamily_unit X (shiftedBlockColumnEquiv d ι)
          (upperTriangularCoefficientFamily X O B N) hT) := by
        congr 1
    _ = parametricPencilSpectralKZero X
          (upperTriangularCoefficientFamily X O B N) hT :=
        parametricPencilSpectralKZero_reindexed X
          (shiftedBlockColumnEquiv d ι) _ hT
    _ = parametricPencilSpectralKZero X O hO +
          parametricPencilSpectralKZero X N hN :=
        parametricPencilSpectralKZero_upperTriangular X O B N hO hN
    _ = (ProjectionFamily.trivial X (Fin (Fintype.card ι))).toKZero +
          parametricPencilSpectralKZero X N hN := by
        rw [parametricPencilSpectralKZero_constantOne]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.Polynomial.BlockPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.ConstantCoefficient
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadDecomposition
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.ShiftDecomposition
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Reindex
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.LowerTriangular
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.UpperTriangular
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadShiftNormalized
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous normalized coefficients of literal graded pad and shift

The checked pointwise block-pencil decompositions become equalities of
continuous normalized coefficient families. Their off-diagonal blocks depend
continuously on the old normalized coefficient.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- The lower-left coefficient produced by literal grade padding. -/
def gradedPaddingOffDiagonal
    (N : C(X, Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ)) :
    C(X, Matrix ι (Fin (d + 1) × ι) ℂ) :=
  ⟨fun x => paddedBlockLower (ι := ι) (d := d) 1 * (1 - N x),
    (continuous_const : Continuous
      (fun _ : X => paddedBlockLower (ι := ι) (d := d) 1)).matrix_mul
        (continuous_const.sub N.continuous)⟩

/-- The upper-right coefficient produced by a literal z-shift. -/
def gradedShiftOffDiagonal
    (N : C(X, Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ)) :
    C(X, Matrix ι (Fin (d + 1) × ι) ℂ) :=
  ⟨fun x => shiftedBlockUpper (ι := ι) (d := d) * N x,
    (continuous_const : Continuous
      (fun _ : X => shiftedBlockUpper (ι := ι) (d := d))).matrix_mul
        N.continuous⟩

/-- The literal padded graded pencil has precisely the reindexed lower
triangular continuous normalized coefficient given by the pointwise
block-pencil decomposition. -/
theorem gradedMatrixBlockPencil_pad_normalized_family
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    gradedMatrixBlockPencilNormalizedCoefficient X
      (gradedMatrixPolynomialPad X a) (gradedMatrixPolynomialPad_unit X a ha) =
    reindexedCoefficientFamily X (paddedBlockIndexEquiv d ι)
      (lowerTriangularCoefficientFamily X
        (gradedMatrixBlockPencilNormalizedCoefficient X a ha)
        (gradedPaddingOffDiagonal X
          (gradedMatrixBlockPencilNormalizedCoefficient X a ha))
        (constantZeroCoefficient X ι)) := by
  apply ContinuousMap.ext
  intro x
  rw [gradedMatrixBlockPencilNormalizedCoefficient_apply,
    gradedMatrixPolynomialPad_apply]
  change normalizedPencilCoefficient (finiteMatrixBlockPencilLeading (d + 1) ι)
      (finiteMatrixBlockPencilConstant
        (finiteMatrixPolynomialPad (fun j => a j x))) =
    Matrix.reindex (paddedBlockIndexEquiv d ι) (paddedBlockIndexEquiv d ι)
      (Matrix.fromBlocks
        (gradedMatrixBlockPencilNormalizedCoefficient X a ha x) 0
        (paddedBlockLower (ι := ι) (d := d) 1 *
          (1 - gradedMatrixBlockPencilNormalizedCoefficient X a ha x)) 0)
  rw [gradedMatrixBlockPencilNormalizedCoefficient_apply]
  apply finiteMatrixBlockPencil_pad_normalized
  exact ha (x, (1 : Circle))

/-- The literal z-shifted graded pencil has precisely the reindexed upper
triangular continuous normalized coefficient given by the pointwise
block-pencil decomposition. -/
theorem gradedMatrixBlockPencil_shift_normalized_family
    (a : Fin (d + 1) → C(X, Matrix ι ι ℂ))
    (ha : ∀ p : X × Circle,
      IsUnit (finiteMatrixBlockPencil (fun j => a j p.1) (p.2 : ℂ))) :
    gradedMatrixBlockPencilNormalizedCoefficient X
      (gradedMatrixPolynomialShift X a) (gradedMatrixPolynomialShift_unit X a ha) =
    reindexedCoefficientFamily X (shiftedBlockColumnEquiv d ι)
      (upperTriangularCoefficientFamily X
        (constantOneCoefficient X ι)
        (gradedShiftOffDiagonal X
          (gradedMatrixBlockPencilNormalizedCoefficient X a ha))
        (gradedMatrixBlockPencilNormalizedCoefficient X a ha)) := by
  apply ContinuousMap.ext
  intro x
  rw [gradedMatrixBlockPencilNormalizedCoefficient_apply,
    gradedMatrixPolynomialShift_apply]
  change normalizedPencilCoefficient (finiteMatrixBlockPencilLeading (d + 1) ι)
      (finiteMatrixBlockPencilConstant
        (finiteMatrixPolynomialShift (fun j => a j x))) =
    Matrix.reindex (shiftedBlockColumnEquiv d ι) (shiftedBlockColumnEquiv d ι)
      (Matrix.fromBlocks 1
        (shiftedBlockUpper (ι := ι) (d := d) *
          gradedMatrixBlockPencilNormalizedCoefficient X a ha x) 0
        (gradedMatrixBlockPencilNormalizedCoefficient X a ha x))
  rw [gradedMatrixBlockPencilNormalizedCoefficient_apply]
  apply finiteMatrixBlockPencil_shift_normalized
  exact ha (x, (1 : Circle))

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadDecomposition
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.ShiftDecomposition
public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadShiftCoefficients
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Reindex
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.TriangularPencil
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Normalized coefficients of literal padded and shifted graded pencils

The exact affine coefficient identities feed the triangular normalization
formulas. The row permutation of the shifted pencil disappears in its
normalized coefficient, leaving the column reindexing.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

private theorem finiteMatrixBlockPencil_basepoint_unit
    (a : Fin (d + 1) → Matrix ι ι ℂ)
    (ha : IsUnit (finiteMatrixBlockPencil a 1)) :
    IsUnit (finiteMatrixBlockPencilLeading d ι +
      finiteMatrixBlockPencilConstant a) := by
  rw [finiteMatrixBlockPencil_affine] at ha
  simpa only [one_smul] using ha

/-- A literally padded polynomial pencil normalizes to the reindexed lower
triangular coefficient with the old normalized coefficient and a zero
added diagonal block. -/
theorem finiteMatrixBlockPencil_pad_normalized
    (a : Fin (d + 1) → Matrix ι ι ℂ)
    (ha : IsUnit (finiteMatrixBlockPencil a 1)) :
    normalizedPencilCoefficient
      (finiteMatrixBlockPencilLeading (d + 1) ι)
      (finiteMatrixBlockPencilConstant (finiteMatrixPolynomialPad a)) =
    Matrix.reindex (paddedBlockIndexEquiv d ι)
      (paddedBlockIndexEquiv d ι)
      (Matrix.fromBlocks
        (normalizedPencilCoefficient
          (finiteMatrixBlockPencilLeading d ι)
          (finiteMatrixBlockPencilConstant a)) 0
        (paddedBlockLower (ι := ι) (d := d) 1 *
          (1 - normalizedPencilCoefficient
            (finiteMatrixBlockPencilLeading d ι)
            (finiteMatrixBlockPencilConstant a))) 0) := by
  obtain ⟨hL, hK⟩ := finiteMatrixBlockPencil_pad_coefficients a
  rw [hL, hK, normalizedPencilCoefficient_reindex,
    normalizedPencilCoefficient_lower_padding]
  exact finiteMatrixBlockPencil_basepoint_unit a ha

/-- A literal z-shifted polynomial pencil normalizes to the reindexed upper
triangular coefficient with an added identity block and the old normalized
coefficient on the diagonal. -/
theorem finiteMatrixBlockPencil_shift_normalized
    (a : Fin (d + 1) → Matrix ι ι ℂ)
    (ha : IsUnit (finiteMatrixBlockPencil a 1)) :
    normalizedPencilCoefficient
      (finiteMatrixBlockPencilLeading (d + 1) ι)
      (finiteMatrixBlockPencilConstant (finiteMatrixPolynomialShift a)) =
    Matrix.reindex (shiftedBlockColumnEquiv d ι)
      (shiftedBlockColumnEquiv d ι)
      (Matrix.fromBlocks 1
        (shiftedBlockUpper (d := d) *
          normalizedPencilCoefficient
            (finiteMatrixBlockPencilLeading d ι)
            (finiteMatrixBlockPencilConstant a)) 0
        (normalizedPencilCoefficient
          (finiteMatrixBlockPencilLeading d ι)
          (finiteMatrixBlockPencilConstant a))) := by
  obtain ⟨hL, hK⟩ := finiteMatrixBlockPencil_shift_coefficients a
  rw [hL, hK, normalizedPencilCoefficient_reindex,
    normalizedPencilCoefficient_upper_shift]
  exact finiteMatrixBlockPencil_basepoint_unit a ha

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

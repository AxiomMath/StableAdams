module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.PadDecomposition
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.ShiftDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Affine coefficients of padded and shifted graded block pencils

The finite index decompositions determine the actual leading and constant
coefficients of each enlarged affine pencil. Consequently their normalized
coefficients are the reindexed triangular coefficients used by the spectral
homotopy lemmas.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

private theorem affine_coefficients_unique {κ : Type*} [Fintype κ]
    (L K L' K' : Matrix κ κ ℂ)
    (h : ∀ z : ℂ, z • L + K = z • L' + K') :
    L = L' ∧ K = K' := by
  have hK := h 0
  simp only [zero_smul, zero_add] at hK
  have hL := h 1
  simp only [one_smul] at hL
  rw [hK] at hL
  exact ⟨add_right_cancel hL, hK⟩

omit [Fintype ι] in
private theorem paddedBlockLower_smul (z : ℂ) :
    paddedBlockLower (ι := ι) (d := d) z = z • paddedBlockLower (ι := ι) (d := d) 1 := by
  ext u c
  by_cases hc : c.1 = Fin.last d
  · by_cases hu : u = c.2
    · simp [paddedBlockLower, hc, hu, Matrix.smul_apply, smul_eq_mul]
    · simp [paddedBlockLower, hc, hu, Matrix.smul_apply]
  · simp [paddedBlockLower, hc, Matrix.smul_apply]

omit [Fintype ι] in
/-- The padded literal graded pencil has these explicit affine coefficients
under the block-index equivalence. -/
theorem finiteMatrixBlockPencil_pad_affine
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencil (finiteMatrixPolynomialPad a) z =
      z • Matrix.reindex (paddedBlockIndexEquiv d ι)
        (paddedBlockIndexEquiv d ι)
        (Matrix.fromBlocks (finiteMatrixBlockPencilLeading d ι) 0
          (paddedBlockLower (ι := ι) (d := d) 1) 0) +
      Matrix.reindex (paddedBlockIndexEquiv d ι)
        (paddedBlockIndexEquiv d ι)
        (Matrix.fromBlocks (finiteMatrixBlockPencilConstant a) 0 0 1) := by
  rw [finiteMatrixBlockPencil_pad_decomposition,
    finiteMatrixBlockPencil_affine, paddedBlockLower_smul]
  have hinner :
      Matrix.fromBlocks
        (z • finiteMatrixBlockPencilLeading d ι + finiteMatrixBlockPencilConstant a) 0
        (z • paddedBlockLower (ι := ι) (d := d) 1)
        (1 : Matrix ι ι ℂ) =
      z • Matrix.fromBlocks (finiteMatrixBlockPencilLeading d ι) 0
          (paddedBlockLower (ι := ι) (d := d) 1) 0 +
        Matrix.fromBlocks (finiteMatrixBlockPencilConstant a) 0 0
          (1 : Matrix ι ι ℂ) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks, Matrix.add_apply, Matrix.smul_apply]
  rw [hinner]
  ext r c
  simp [Matrix.reindex_apply, Matrix.add_apply, Matrix.smul_apply]

/-- The actual leading and constant coefficients of the padded pencil are
the reindexed lower triangular coefficients. -/
theorem finiteMatrixBlockPencil_pad_coefficients
    (a : Fin (d + 1) → Matrix ι ι ℂ) :
    finiteMatrixBlockPencilLeading (d + 1) ι =
      Matrix.reindex (paddedBlockIndexEquiv d ι)
        (paddedBlockIndexEquiv d ι)
        (Matrix.fromBlocks (finiteMatrixBlockPencilLeading d ι) 0
          (paddedBlockLower (ι := ι) (d := d) 1) 0) ∧
    finiteMatrixBlockPencilConstant (finiteMatrixPolynomialPad a) =
      Matrix.reindex (paddedBlockIndexEquiv d ι)
        (paddedBlockIndexEquiv d ι)
        (Matrix.fromBlocks (finiteMatrixBlockPencilConstant a) 0 0 1) := by
  apply affine_coefficients_unique
  intro z
  calc
    z • finiteMatrixBlockPencilLeading (d + 1) ι +
        finiteMatrixBlockPencilConstant (finiteMatrixPolynomialPad a) =
      finiteMatrixBlockPencil (finiteMatrixPolynomialPad a) z :=
        (finiteMatrixBlockPencil_affine _ z).symm
    _ = _ := finiteMatrixBlockPencil_pad_affine a z

omit [Fintype ι] in
/-- The shifted literal graded pencil has these explicit affine coefficients
under its row and column equivalences. -/
theorem finiteMatrixBlockPencil_shift_affine
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencil (finiteMatrixPolynomialShift a) z =
      z • Matrix.reindex (shiftedBlockRowEquiv d ι)
        (shiftedBlockColumnEquiv d ι)
        (Matrix.fromBlocks (-1 : Matrix ι ι ℂ) 0 0
          (finiteMatrixBlockPencilLeading d ι)) +
      Matrix.reindex (shiftedBlockRowEquiv d ι)
        (shiftedBlockColumnEquiv d ι)
        (Matrix.fromBlocks 0 (shiftedBlockUpper (d := d)) 0
          (finiteMatrixBlockPencilConstant a)) := by
  rw [finiteMatrixBlockPencil_shift_decomposition,
    finiteMatrixBlockPencil_affine]
  have hinner :
      Matrix.fromBlocks ((-z) • (1 : Matrix ι ι ℂ))
        (shiftedBlockUpper (d := d)) 0
        (z • finiteMatrixBlockPencilLeading d ι + finiteMatrixBlockPencilConstant a) =
      z • Matrix.fromBlocks (-1 : Matrix ι ι ℂ) 0 0
          (finiteMatrixBlockPencilLeading d ι) +
        Matrix.fromBlocks 0 (shiftedBlockUpper (d := d)) 0
          (finiteMatrixBlockPencilConstant a) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks, Matrix.add_apply, Matrix.smul_apply]
  rw [hinner]
  ext r c
  simp [Matrix.reindex_apply, Matrix.add_apply, Matrix.smul_apply]

/-- The actual leading and constant coefficients of the shifted pencil are
the reindexed row-swapped upper triangular coefficients. -/
theorem finiteMatrixBlockPencil_shift_coefficients
    (a : Fin (d + 1) → Matrix ι ι ℂ) :
    finiteMatrixBlockPencilLeading (d + 1) ι =
      Matrix.reindex (shiftedBlockRowEquiv d ι)
        (shiftedBlockColumnEquiv d ι)
        (Matrix.fromBlocks (-1 : Matrix ι ι ℂ) 0 0
          (finiteMatrixBlockPencilLeading d ι)) ∧
    finiteMatrixBlockPencilConstant (finiteMatrixPolynomialShift a) =
      Matrix.reindex (shiftedBlockRowEquiv d ι)
        (shiftedBlockColumnEquiv d ι)
        (Matrix.fromBlocks 0 (shiftedBlockUpper (d := d)) 0
          (finiteMatrixBlockPencilConstant a)) := by
  apply affine_coefficients_unique
  intro z
  calc
    z • finiteMatrixBlockPencilLeading (d + 1) ι +
        finiteMatrixBlockPencilConstant (finiteMatrixPolynomialShift a) =
      finiteMatrixBlockPencil (finiteMatrixPolynomialShift a) z :=
        (finiteMatrixBlockPencil_affine _ z).symm
    _ = _ := finiteMatrixBlockPencil_shift_affine a z

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

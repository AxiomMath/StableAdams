module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.BlockPencil
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grade padding and multiplication by the circle coordinate

The finite block pencil has an advertised grade, so a zero top coefficient
really increases its block size. Appending zero leaves the polynomial fixed;
prepending zero multiplies it by the complex variable. Both operations
preserve invertibility of the corresponding block pencil on the unit circle,
including when the former leading coefficient is singular.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- Increase the advertised polynomial grade by appending a zero coefficient. -/
def finiteMatrixPolynomialPad
    (a : Fin (d + 1) → Matrix ι ι ℂ) :
    Fin (d + 2) → Matrix ι ι ℂ :=
  Fin.snoc a 0

/-- Multiply the polynomial by the complex variable, leaving its former
coefficients in the next higher positions. -/
def finiteMatrixPolynomialShift
    (a : Fin (d + 1) → Matrix ι ι ℂ) :
    Fin (d + 2) → Matrix ι ι ℂ :=
  Fin.cons 0 a

omit [Fintype ι] [DecidableEq ι] in
/-- Zero coefficient padding leaves the evaluated polynomial unchanged. -/
theorem finiteMatrixPolynomialEval_pad
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixPolynomialEval (finiteMatrixPolynomialPad a) z =
      finiteMatrixPolynomialEval a z := by
  simp [finiteMatrixPolynomialEval, finiteMatrixPolynomialPad,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype ι] [DecidableEq ι] in
/-- Prepending zero multiplies the evaluated polynomial by the variable. -/
theorem finiteMatrixPolynomialEval_shift
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixPolynomialEval (finiteMatrixPolynomialShift a) z =
      z • finiteMatrixPolynomialEval a z := by
  unfold finiteMatrixPolynomialEval finiteMatrixPolynomialShift
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    one_smul, Fin.val_succ, zero_add]
  calc
    (∑ j : Fin (d + 1), z ^ (j.val + 1) • a j) =
        ∑ j : Fin (d + 1), z • (z ^ j.val • a j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [pow_succ, mul_comm, mul_smul]
    _ = z • ∑ j : Fin (d + 1), z ^ j.val • a j := by
      rw [Finset.smul_sum]

/-- The larger padded block pencil is invertible precisely when the original
polynomial is; no highest-coefficient assumption is made. -/
theorem finiteMatrixBlockPencil_pad_isUnit_iff
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    IsUnit (finiteMatrixBlockPencil (finiteMatrixPolynomialPad a) z) ↔
      IsUnit (finiteMatrixPolynomialEval a z) := by
  rw [finiteMatrixBlockPencil_isUnit_iff,
    finiteMatrixPolynomialEval_pad]

/-- The shifted block pencil stays invertible wherever the variable and
the old polynomial evaluation are invertible. -/
theorem finiteMatrixBlockPencil_shift_isUnit
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ)
    (hz : z ≠ 0) (ha : IsUnit (finiteMatrixPolynomialEval a z)) :
    IsUnit (finiteMatrixBlockPencil (finiteMatrixPolynomialShift a) z) := by
  rw [finiteMatrixBlockPencil_isUnit_iff, finiteMatrixPolynomialEval_shift]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp ha)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

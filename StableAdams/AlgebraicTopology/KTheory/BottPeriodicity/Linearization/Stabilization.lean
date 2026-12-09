module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.BlockPencil
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Elementary stabilization of an arbitrary matrix polynomial pencil

An explicit family keeps the polynomial Schur complement fixed while the
block pencil deforms to the original polynomial with identity blocks.
The algebraic path exists for all complex parameters; continuity of
parameter families is supplied separately.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

/-- All the positive-degree terms of a finite matrix polynomial. -/
def finiteMatrixPolynomialTailEval
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑ j : Fin d, z ^ (Fin.succ j).val • a (Fin.succ j)

omit [Fintype ι] [DecidableEq ι] in
private theorem finiteMatrixPolynomialEval_eq_head_add_tail
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixPolynomialEval a z = a 0 + finiteMatrixPolynomialTailEval a z := by
  unfold finiteMatrixPolynomialEval finiteMatrixPolynomialTailEval
  rw [Fin.sum_univ_succ]
  simp

/-- The coefficient path that keeps the Schur complement equal to the
original polynomial. -/
def finiteMatrixBlockPencilHomotopyCoefficients
    (a : Fin (d + 1) → Matrix ι ι ℂ) (t z : ℂ) :
    Fin (d + 1) → Matrix ι ι ℂ :=
  fun j => if j = 0 then
    finiteMatrixPolynomialEval a z -
      finiteMatrixPolynomialTailEval (fun k => t • a k) (t * z)
    else t • a j

omit [Fintype ι] [DecidableEq ι] in
private theorem finiteMatrixBlockPencilHomotopyCoefficients_eval
    (a : Fin (d + 1) → Matrix ι ι ℂ) (t z : ℂ) :
    finiteMatrixPolynomialEval
      (finiteMatrixBlockPencilHomotopyCoefficients a t z) (t * z) =
      finiteMatrixPolynomialEval a z := by
  rw [finiteMatrixPolynomialEval_eq_head_add_tail]
  simp only [finiteMatrixBlockPencilHomotopyCoefficients, ite_true]
  have htail :
      finiteMatrixPolynomialTailEval
        (finiteMatrixBlockPencilHomotopyCoefficients a t z) (t * z) =
        finiteMatrixPolynomialTailEval (fun j => t • a j) (t * z) := by
    unfold finiteMatrixPolynomialTailEval
    apply Finset.sum_congr rfl
    intro j hj
    simp [finiteMatrixBlockPencilHomotopyCoefficients]
  rw [htail]
  exact sub_add_cancel _ _

/-- The polynomial stabilized by identity blocks. -/
def finiteMatrixPolynomialStabilized
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ :=
  finiteMatrixBlockPencil
    (fun j => if j = 0 then finiteMatrixPolynomialEval a z else 0) 0

/-- An explicit algebraic path between the stabilized polynomial and its
block pencil. -/
def finiteMatrixBlockPencilHomotopy
    (a : Fin (d + 1) → Matrix ι ι ℂ) (t z : ℂ) :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ :=
  finiteMatrixBlockPencil
    (finiteMatrixBlockPencilHomotopyCoefficients a t z) (t * z)

/-- Every stage of the elementary linearization path is invertible exactly
when the original matrix polynomial is invertible. -/
theorem finiteMatrixBlockPencilHomotopy_isUnit_iff
    (a : Fin (d + 1) → Matrix ι ι ℂ) (t z : ℂ) :
    IsUnit (finiteMatrixBlockPencilHomotopy a t z) ↔
      IsUnit (finiteMatrixPolynomialEval a z) := by
  unfold finiteMatrixBlockPencilHomotopy
  rw [finiteMatrixBlockPencil_isUnit_iff,
    finiteMatrixBlockPencilHomotopyCoefficients_eval]

/- At the beginning of the path we have the original polynomial plus
identity blocks. -/
omit [Fintype ι] in theorem finiteMatrixBlockPencilHomotopy_zero
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencilHomotopy a 0 z =
      finiteMatrixPolynomialStabilized a z := by
  unfold finiteMatrixBlockPencilHomotopy finiteMatrixPolynomialStabilized
  simp only [zero_mul]
  congr 1
  funext j
  by_cases hj : j = 0
  · subst j
    simp [finiteMatrixBlockPencilHomotopyCoefficients,
      finiteMatrixPolynomialTailEval]
  · simp [finiteMatrixBlockPencilHomotopyCoefficients, hj]

/- At the end of the path we recover the exact arbitrary-degree block pencil. -/
omit [Fintype ι] in theorem finiteMatrixBlockPencilHomotopy_one
    (a : Fin (d + 1) → Matrix ι ι ℂ) (z : ℂ) :
    finiteMatrixBlockPencilHomotopy a 1 z = finiteMatrixBlockPencil a z := by
  unfold finiteMatrixBlockPencilHomotopy
  simp only [one_mul]
  congr 1
  funext j
  by_cases hj : j = 0
  · subst j
    simp [finiteMatrixBlockPencilHomotopyCoefficients,
      finiteMatrixPolynomialEval_eq_head_add_tail]
  · simp [finiteMatrixBlockPencilHomotopyCoefficients, hj]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

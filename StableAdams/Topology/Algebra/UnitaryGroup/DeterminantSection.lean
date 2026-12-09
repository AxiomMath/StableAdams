module

public import StableAdams.Topology.Algebra.UnitaryGroup.Determinant
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A continuous diagonal section of finite-unitary determinant

For every positive matrix size, put a circle element in the first diagonal
entry and ones elsewhere. This gives a continuous section of determinant.
The determinant-one remainder and its loop contraction are separate steps.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

/-- The entries of the finite diagonal section. -/
def unitaryDiagonalEntries (n : ℕ) (z : Circle) : Fin (1 + n) → ℂ :=
  fun i => if i = 0 then z else 1

private theorem unitaryDiagonalEntries_star_mul (n : ℕ) (z : Circle)
    (i : Fin (1 + n)) :
    star (unitaryDiagonalEntries n z i) * unitaryDiagonalEntries n z i = 1 := by
  by_cases hi : i = 0
  · simpa [unitaryDiagonalEntries, hi, Complex.star_def,
      ← Circle.coe_inv_eq_conj] using
      congrArg (fun w : Circle => (w : ℂ)) (inv_mul_cancel₀ z.coe_ne_zero)
  · simp [unitaryDiagonalEntries, hi]

private theorem unitaryDiagonalEntries_mul_star (n : ℕ) (z : Circle)
    (i : Fin (1 + n)) :
    unitaryDiagonalEntries n z i * star (unitaryDiagonalEntries n z i) = 1 := by
  by_cases hi : i = 0
  · simpa [unitaryDiagonalEntries, hi, Complex.star_def,
      ← Circle.coe_inv_eq_conj] using
      congrArg (fun w : Circle => (w : ℂ)) (mul_inv_cancel₀ z.coe_ne_zero)
  · simp [unitaryDiagonalEntries, hi]

/-- The diagonal circle element is unitary in every positive finite size. -/
def unitaryDiagonal (n : ℕ) (z : Circle) : UnitaryMatrices (1 + n) := by
  refine ⟨Matrix.diagonal (unitaryDiagonalEntries n z), ?_⟩
  constructor
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    exact unitaryDiagonalEntries_star_mul n z i
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    exact unitaryDiagonalEntries_mul_star n z i

private theorem unitaryDiagonalEntries_prod (n : ℕ) (z : Circle) :
    (∏ i : Fin (1 + n), unitaryDiagonalEntries n z i) = (z : ℂ) := by
  simp [unitaryDiagonalEntries]

/-- Taking determinant after the finite diagonal section is the identity
on the complex unit circle. -/
theorem unitaryDiagonal_detCircle (n : ℕ) (z : Circle) :
    (unitaryDiagonal n z).detCircle = z := by
  apply Circle.ext
  change (Matrix.diagonal (unitaryDiagonalEntries n z)).det = (z : ℂ)
  rw [Matrix.det_diagonal]
  exact unitaryDiagonalEntries_prod n z

private theorem continuous_unitaryDiagonalEntries (n : ℕ) :
    Continuous (fun z : Circle => unitaryDiagonalEntries n z) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simpa [unitaryDiagonalEntries, hi] using
      (show Continuous (fun z : Circle => (z : ℂ)) by fun_prop)
  · simpa [unitaryDiagonalEntries, hi] using
      (continuous_const : Continuous (fun _ : Circle => (1 : ℂ)))

/-- The finite diagonal section is continuous. -/
theorem continuous_unitaryDiagonal (n : ℕ) :
    Continuous (unitaryDiagonal n) := by
  apply Continuous.subtype_mk
  exact (continuous_unitaryDiagonalEntries n).matrix_diagonal

/-- Bundled continuous finite diagonal section of determinant. -/
def unitaryDiagonalSection (n : ℕ) : C(Circle, UnitaryMatrices (1 + n)) :=
  ⟨unitaryDiagonal n, continuous_unitaryDiagonal n⟩

/-- Place any continuous circle-valued function into the first entry of
finite unitary matrices. -/
def unitaryDiagonalMap {X : Type*} [TopologicalSpace X] (n : ℕ)
    (f : C(X, Circle)) : C(X, UnitaryMatrices (1 + n)) :=
  (unitaryDiagonalSection n).comp f

/-- The determinant of a diagonally embedded circle-valued function is
the original function. -/
theorem unitaryDiagonalMap_determinant {X : Type*} [TopologicalSpace X]
    (n : ℕ) (f : C(X, Circle)) :
    (unitaryDeterminant (1 + n)).comp (unitaryDiagonalMap n f) = f := by
  ext x
  exact congrArg (fun w : Circle => (w : ℂ))
    (unitaryDiagonal_detCircle n (f x))

/-- A literal Euclidean-circle loop has a finite diagonal unitary lift. -/
def unitaryDiagonalLoop (n : ℕ) (f : C(CircleOne, Circle)) :
    C(CircleOne, UnitaryMatrices (1 + n)) :=
  unitaryDiagonalMap n f

/-- Determinant recovers the original literal Euclidean-circle loop. -/
theorem unitaryDiagonalLoop_determinant (n : ℕ)
    (f : C(CircleOne, Circle)) :
    unitaryLoopDeterminant (unitaryDiagonalLoop n f) = f :=
  unitaryDiagonalMap_determinant n f

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

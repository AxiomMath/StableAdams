module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.GramDeterminant
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A stable determinant for any raw rank-one projection column

The first column is a nonzero vector in a projection range and the remaining
columns are standard basis vectors. A rectangular partial isometry sends them
to a square matrix with nonzero determinant. Its determinant has precisely the
scaling weight of the first column.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped Matrix

/-- Append standard basis columns to an arbitrary finite complex column. -/
def tensorStabilizedColumn {m n : ℕ} (a : Matrix (Fin m) (Fin 1) ℂ) :
    Matrix (Fin m ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
  Matrix.fromBlocks a 0 0 1

/-- Continuity of the stabilized matrix follows from continuity of the first
column. -/
theorem continuous_tensorStabilizedColumn {X : Type*} [TopologicalSpace X]
    {m n : ℕ} {a : X → Matrix (Fin m) (Fin 1) ℂ}
    (ha : Continuous a) :
    Continuous fun x => tensorStabilizedColumn (n := n) (a x) := by
  refine continuous_matrix fun i j => ?_
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          simpa [tensorStabilizedColumn] using ha.matrix_elem i j
      | inr j =>
          simpa [tensorStabilizedColumn] using
            (continuous_const : Continuous fun _ : X => (0 : ℂ))
  | inr i =>
      cases j with
      | inl j =>
          simpa [tensorStabilizedColumn] using
            (continuous_const : Continuous fun _ : X => (0 : ℂ))
      | inr j =>
          simpa [tensorStabilizedColumn] using
            (continuous_const : Continuous fun _ : X =>
              (1 : Matrix (Fin n) (Fin n) ℂ) i j)

/-- The Gram matrix of a stabilized partial isometry column is block
diagonal. -/
theorem tensorStabilizedColumn_gram {m n : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ)
    (V : Matrix (Fin 1 ⊕ Fin n) (Fin m ⊕ Fin n) ℂ)
    (a : Matrix (Fin m) (Fin 1) ℂ) (r : ℂ)
    (hV : Vᴴ * V = Matrix.fromBlocks P 0 0 1)
    (hfixed : P * a = a) (ha : aᴴ * a = !![r]) :
    (V * tensorStabilizedColumn (n := n) a)ᴴ *
      (V * tensorStabilizedColumn (n := n) a) =
        Matrix.fromBlocks !![r] 0 0 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    (tensorStabilizedColumn (n := n) a)ᴴ * Vᴴ *
        (V * tensorStabilizedColumn a) =
      (tensorStabilizedColumn a)ᴴ * (Vᴴ * V) * tensorStabilizedColumn a := by
        simp only [Matrix.mul_assoc]
    _ = (tensorStabilizedColumn a)ᴴ *
          Matrix.fromBlocks P 0 0 1 * tensorStabilizedColumn a := by rw [hV]
    _ = Matrix.fromBlocks (aᴴ * (P * a)) 0 0 1 := by
          simp [tensorStabilizedColumn, Matrix.fromBlocks_conjTranspose,
            Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    _ = Matrix.fromBlocks !![r] 0 0 1 := by rw [hfixed, ha]

/-- The stable determinant is nonzero when the raw column has nonzero Gram
scalar. -/
theorem tensorStableDet_ne_zero {m n : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ)
    (V : Matrix (Fin 1 ⊕ Fin n) (Fin m ⊕ Fin n) ℂ)
    (a : Matrix (Fin m) (Fin 1) ℂ) (r : ℂ) (hr : r ≠ 0)
    (hV : Vᴴ * V = Matrix.fromBlocks P 0 0 1)
    (hfixed : P * a = a) (ha : aᴴ * a = !![r]) :
    (V * tensorStabilizedColumn (n := n) a).det ≠ 0 :=
  det_ne_zero_of_gram_block (tensorStabilizedColumn_gram P V a r hV hfixed ha) hr

private theorem tensorColumn_mul_scalar {m : ℕ}
    (a : Matrix (Fin m) (Fin 1) ℂ) (c : ℂ) :
    a * !![c] = c • a := by
  ext i j
  fin_cases j
  simp [Matrix.mul_apply, smul_eq_mul, mul_comm]

/-- Scaling the raw first column becomes right multiplication by a diagonal
matrix. -/
theorem tensorStabilizedColumn_smul {m n : ℕ}
    (a : Matrix (Fin m) (Fin 1) ℂ) (c : ℂ) :
    tensorStabilizedColumn (n := n) (c • a) =
      tensorStabilizedColumn a * Matrix.fromBlocks !![c] 0 0 1 := by
  calc
    tensorStabilizedColumn (n := n) (c • a) =
        Matrix.fromBlocks (a * !![c]) 0 0 1 := by
          rw [tensorColumn_mul_scalar]
          rfl
    _ = tensorStabilizedColumn a * Matrix.fromBlocks !![c] 0 0 1 := by
      simp [tensorStabilizedColumn, Matrix.fromBlocks_multiply]

/-- The stable determinant has the exact weight of the first column. -/
theorem tensorStableDet_smul {m n : ℕ}
    (V : Matrix (Fin 1 ⊕ Fin n) (Fin m ⊕ Fin n) ℂ)
    (a : Matrix (Fin m) (Fin 1) ℂ) (c : ℂ) :
    (V * tensorStabilizedColumn (n := n) (c • a)).det =
      c * (V * tensorStabilizedColumn a).det := by
  rw [tensorStabilizedColumn_smul, ← Matrix.mul_assoc, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one_of]
  simp [mul_comm]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

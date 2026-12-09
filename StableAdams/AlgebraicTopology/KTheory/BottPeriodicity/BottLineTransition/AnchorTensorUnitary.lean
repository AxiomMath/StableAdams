module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorUnitary
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.TensorColumn
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Finite tensor stabilization of the fixed Bott anchor unitary

The constant Bott anchor unitary acts on the Bott factor of every finite
matrix tensor. Its conjugation carries the anchored tensor projection to
the tensor with the first-coordinate line.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix

private theorem tensorMatrix_one_one (m n : ℕ) :
    tensorMatrix (1 : Matrix (Fin m) (Fin m) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [tensorMatrix_eq_kron]
  exact kron_one_one (multiplicationPairing ℂ) (by simp)

/-- The Bott anchor unitary tensored with a finite identity matrix. -/
def positiveBottAnchorTensorUnitary (n : ℕ) : UnitaryMatrices (n * 2) := by
  refine ⟨tensorMatrix (1 : Matrix (Fin n) (Fin n) ℂ)
    positiveBottAnchorUnitary.1, ?_⟩
  constructor
  · rw [tensorMatrix_conjTranspose, tensorMatrix_mul,
      Matrix.conjTranspose_one, Matrix.one_mul,
      positiveBottAnchorUnitary.2.1]
    exact tensorMatrix_one_one n 2
  · rw [tensorMatrix_conjTranspose, tensorMatrix_mul,
      Matrix.conjTranspose_one, Matrix.mul_one,
      positiveBottAnchorUnitary.2.2]
    exact tensorMatrix_one_one n 2

/-- On every finite fiber, tensoring the fixed unitary diagonalizes the
actual Bott anchor projection. -/
theorem positiveBottAnchorTensorUnitary_conjugates (n : ℕ)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    (positiveBottAnchorTensorUnitary n).1 *
        tensorMatrix P (bottProjection positiveBottAnchor.1) *
        (positiveBottAnchorTensorUnitary n).1ᴴ =
      tensorMatrix P positiveBottFirstProjection := by
  change (tensorMatrix (1 : Matrix (Fin n) (Fin n) ℂ)
      positiveBottAnchorUnitary.1) *
    tensorMatrix P (bottProjection positiveBottAnchor.1) *
    (tensorMatrix (1 : Matrix (Fin n) (Fin n) ℂ)
      positiveBottAnchorUnitary.1)ᴴ =
    tensorMatrix P positiveBottFirstProjection
  rw [tensorMatrix_conjTranspose, Matrix.conjTranspose_one,
    tensorMatrix_mul, tensorMatrix_mul,
    Matrix.one_mul, Matrix.mul_one,
    positiveBottAnchorUnitary_conjugates]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

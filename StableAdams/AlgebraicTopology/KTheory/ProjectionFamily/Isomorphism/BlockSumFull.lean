module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Block sum of a finite projection frame with a full identity frame

This finite matrix operation keeps the original partial isometry and adds a
constant identity frame. It will align a rank-one sphere clutching loop with
the corresponding diagonal loop in an arbitrary finite unitary group.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m r : ℕ}
    {p : ProjectionFamily X (Fin m)}

private def blockFullMatrix
    (e : ProjectionIso p (fullFamily X r)) (n : ℕ) (x : X) :
    Matrix (Fin (r + n)) (Fin (m + n)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (e.hom x) 0 0 1)

/-- Add a constant identity frame to a full-target partial isometry. -/
def blockFull
    (e : ProjectionIso p (fullFamily X r)) (n : ℕ) :
    ProjectionIso (p.blockDirectSum (fullFamily X n))
      (fullFamily X (r + n)) where
  hom := blockFullMatrix e n
  continuous_hom := by
    refine continuous_matrix fun i j => ?_
    classical
    simp only [blockFullMatrix, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        simpa [Matrix.fromBlocks, hi, hj] using e.continuous_hom.matrix_elem a b
      | inr b =>
        simpa [Matrix.fromBlocks, hi, hj] using
          (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
    | inr a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        simpa [Matrix.fromBlocks, hi, hj] using
          (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
      | inr b =>
        simpa [Matrix.fromBlocks, hi, hj] using
          (continuous_const : Continuous
            (fun _ : X => (1 : Matrix (Fin n) (Fin n) ℂ) a b))
  adjoint_mul x := by
    rw [ProjectionFamily.blockDirectSum_apply, fullFamily_apply]
    let A : Matrix (Fin r ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks (e.hom x) 0 0 1
    have hA : Aᴴ * A = Matrix.fromBlocks (p x) 0 0 1 := by
      simp [A, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, e.adjoint_mul x]
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv A =
        blockSum (p x) (1 : Matrix (Fin n) (Fin n) ℂ)
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv A =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (p x) 0 0 1)
    rw [← hA]
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
  mul_adjoint x := by
    rw [fullFamily_apply]
    let A : Matrix (Fin r ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks (e.hom x) 0 0 1
    have hA : A * Aᴴ = 1 := by
      simp [A, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, e.mul_adjoint x, fullFamily_apply,
        Matrix.fromBlocks_one]
    change Matrix.reindex finSumFinEquiv finSumFinEquiv A *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ = 1
    rw [show Matrix.reindex finSumFinEquiv finSumFinEquiv A *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (A * Aᴴ) by
        simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv]]
    rw [hA]
    exact Matrix.submatrix_one_equiv _

@[simp] theorem blockFull_hom
    (e : ProjectionIso p (fullFamily X r)) (n : ℕ) (x : X) :
    (e.blockFull n).hom x =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (e.hom x) 0 0 1) := rfl

/-- Multiplication of two full-target block frames has the expected
block-diagonal transition matrix. -/
theorem blockFullMatrix_mul_conjTranspose
    {m r n : ℕ} (A B : Matrix (Fin r) (Fin m) ℂ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks B 0 0 (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ =
      blockSum (A * Bᴴ) (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp [blockSum, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

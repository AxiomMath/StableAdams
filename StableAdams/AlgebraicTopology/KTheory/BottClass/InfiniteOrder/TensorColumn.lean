module

public import Mathlib.Topology.Instances.Matrix
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Canonical vectors in actual Bott tensor powers

The rectangular Kronecker product keeps the finite matrix indices used by
the projection-family tensor operation.  Its one-column specialization is
the tautological tensor vector over punctured complex two-space.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory
open scoped Matrix

/-- Rectangular complex Kronecker multiplication reindexed onto finite
products of the matrix dimensions. -/
def tensorMatrix {m m' n n' : ℕ}
    (A : Matrix (Fin m) (Fin m') ℂ)
    (B : Matrix (Fin n) (Fin n') ℂ) :
    Matrix (Fin (m * n)) (Fin (m' * n')) ℂ :=
  (Matrix.kroneckerMap (fun x y : ℂ => x * y) A B).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

/-- Matrix multiplication factors over the rectangular Kronecker product. -/
theorem tensorMatrix_mul {m m' m'' n n' n'' : ℕ}
    (A : Matrix (Fin m) (Fin m') ℂ)
    (B : Matrix (Fin n) (Fin n') ℂ)
    (C : Matrix (Fin m') (Fin m'') ℂ)
    (D : Matrix (Fin n') (Fin n'') ℂ) :
    tensorMatrix A B * tensorMatrix C D =
      tensorMatrix (A * C) (B * D) := by
  unfold tensorMatrix
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- Taking the adjoint factors over the rectangular Kronecker product. -/
theorem tensorMatrix_conjTranspose {m m' n n' : ℕ}
    (A : Matrix (Fin m) (Fin m') ℂ)
    (B : Matrix (Fin n) (Fin n') ℂ) :
    (tensorMatrix A B)ᴴ = tensorMatrix Aᴴ Bᴴ := by
  unfold tensorMatrix
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- The generic tensor matrix agrees with the projection K₀ tensor matrix
when both factors are square. -/
theorem tensorMatrix_eq_kron {m n : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    tensorMatrix P Q = kron (multiplicationPairing ℂ) P Q := by
  rfl

/-- Tensor product of two one-column complex matrices. -/
def tensorLineColumn {m n : ℕ}
    (a : Matrix (Fin m) (Fin 1) ℂ)
    (b : Matrix (Fin n) (Fin 1) ℂ) :
    Matrix (Fin (m * n)) (Fin 1) ℂ :=
  tensorMatrix a b

/-- The tensor line column's Gram scalar is the product of the two Gram
scalars. -/
theorem tensorLineColumn_gram {m n : ℕ}
    (a : Matrix (Fin m) (Fin 1) ℂ)
    (b : Matrix (Fin n) (Fin 1) ℂ) :
    (tensorLineColumn a b)ᴴ * tensorLineColumn a b =
      !![((aᴴ * a) 0 0) * ((bᴴ * b) 0 0)] := by
  change (tensorMatrix a b)ᴴ * tensorMatrix a b = _
  rw [tensorMatrix_conjTranspose, tensorMatrix_mul]
  ext i j
  fin_cases i
  fin_cases j
  have hp : (finProdFinEquiv.symm (0 : Fin (1 * 1))).1 = 0 := Subsingleton.elim _ _
  have hq : (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 = 0 := Subsingleton.elim _ _
  simp [tensorMatrix, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, hp, hq]

/-- Left scalar multiplication passes through the tensor line column. -/
theorem tensorLineColumn_smul_left {m n : ℕ}
    (c : ℂ) (a : Matrix (Fin m) (Fin 1) ℂ)
    (b : Matrix (Fin n) (Fin 1) ℂ) :
    tensorLineColumn (c • a) b = c • tensorLineColumn a b := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases j
  simp [tensorLineColumn, tensorMatrix, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, smul_eq_mul]
  ring

/-- Right scalar multiplication passes through the tensor line column. -/
theorem tensorLineColumn_smul_right {m n : ℕ}
    (c : ℂ) (a : Matrix (Fin m) (Fin 1) ℂ)
    (b : Matrix (Fin n) (Fin 1) ℂ) :
    tensorLineColumn a (c • b) = c • tensorLineColumn a b := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases j
  simp [tensorLineColumn, tensorMatrix, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply, smul_eq_mul, mul_left_comm]

/-- Pointwise tensoring of finite complex matrices is continuous. -/
theorem continuous_tensorMatrix {X : Type*} [TopologicalSpace X]
    {m m' n n' : ℕ}
    {A : X → Matrix (Fin m) (Fin m') ℂ}
    {B : X → Matrix (Fin n) (Fin n') ℂ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => tensorMatrix (A x) (B x) := by
  refine continuous_matrix fun i j => ?_
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  have h := (hA.matrix_elem i₁ j₁).mul (hB.matrix_elem i₂ j₂)
  convert h using 1
  funext x
  simp [tensorMatrix, Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Normalized pencils of lower block-triangular coefficients

The normalized pencil of a lower block-triangular matrix remains lower
block triangular. Its circle invertibility depends only on the two diagonal
pencils, so the off-diagonal block can be scaled through a boundary-invertible
path.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
/-- The normalized pencil commutes with lower block-triangular assembly. -/
theorem normalizedPencil_fromBlocks_zero₁₂
    (A : Matrix ι ι ℂ) (B : Matrix κ ι ℂ) (C : Matrix κ κ ℂ) (z : ℂ) :
    1 + (z - 1) • Matrix.fromBlocks A 0 B C =
      Matrix.fromBlocks (1 + (z - 1) • A) 0 ((z - 1) • B)
        (1 + (z - 1) • C) := by
  calc
    1 + (z - 1) • Matrix.fromBlocks A 0 B C =
        Matrix.fromBlocks 1 0 0 1 +
          (z - 1) • Matrix.fromBlocks A 0 B C := by rw [Matrix.fromBlocks_one]
    _ = Matrix.fromBlocks (1 + (z - 1) • A) 0 ((z - 1) • B)
        (1 + (z - 1) • C) := by
          rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
          simp

/-- Invertibility of a lower block-triangular normalized pencil is exactly
invertibility of its two diagonal normalized pencils. -/
theorem normalizedPencil_fromBlocks_zero₁₂_isUnit_iff
    (A : Matrix ι ι ℂ) (B : Matrix κ ι ℂ) (C : Matrix κ κ ℂ) (z : ℂ) :
    IsUnit (1 + (z - 1) • Matrix.fromBlocks A 0 B C) ↔
      IsUnit (1 + (z - 1) • A) ∧ IsUnit (1 + (z - 1) • C) := by
  rw [normalizedPencil_fromBlocks_zero₁₂]
  exact Matrix.isUnit_fromBlocks_zero₁₂

/-- Any real scaling of the off-diagonal block preserves the normalized
pencil boundary whenever both diagonal pencils are invertible. -/
theorem normalizedPencil_fromBlocks_scaled_isUnit
    (A : Matrix ι ι ℂ) (B : Matrix κ ι ℂ) (C : Matrix κ κ ℂ)
    (z : ℂ) (t : ℝ)
    (hA : IsUnit (1 + (z - 1) • A))
    (hC : IsUnit (1 + (z - 1) • C)) :
    IsUnit (1 + (z - 1) • Matrix.fromBlocks A 0 (t • B) C) :=
  (normalizedPencil_fromBlocks_zero₁₂_isUnit_iff A (t • B) C z).2 ⟨hA, hC⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

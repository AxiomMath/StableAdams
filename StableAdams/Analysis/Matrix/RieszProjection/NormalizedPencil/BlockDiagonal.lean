module

public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalization of a diagonal affine matrix pencil

The coefficient of a normalized affine pencil splits across a diagonal sum
when the value at the circle base point is invertible in both summands.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

/-- Normalizing a diagonal sum of two invertible-at-one affine pencils
normalizes the two summands separately. -/
theorem normalizedPencilCoefficient_fromBlocks_diagonal
    (a b : Matrix α α ℂ) (c d : Matrix β β ℂ)
    (hab : IsUnit (a + b)) (hcd : IsUnit (c + d)) :
    normalizedPencilCoefficient
      (Matrix.fromBlocks a 0 0 c)
      (Matrix.fromBlocks b 0 0 d) =
    Matrix.fromBlocks (normalizedPencilCoefficient a b) 0 0
      (normalizedPencilCoefficient c d) := by
  let L : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks a 0 0 c
  let K : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks b 0 0 d
  let M : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    Matrix.fromBlocks (a + b) 0 0 (c + d)
  let N : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    Matrix.fromBlocks (normalizedPencilCoefficient a b) 0 0
      (normalizedPencilCoefficient c d)
  have hsum : L + K = M := by
    simp [L, K, M, Matrix.fromBlocks_add]
  have hM : IsUnit M := by
    change IsUnit (Matrix.fromBlocks (a + b) 0 0 (c + d))
    exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hab, hcd⟩
  have hA : (a + b) * normalizedPencilCoefficient a b = a := by
    exact Matrix.mul_nonsing_inv_cancel_left (a + b) a
      ((Matrix.isUnit_iff_isUnit_det _).mp hab)
  have hC : (c + d) * normalizedPencilCoefficient c d = c := by
    exact Matrix.mul_nonsing_inv_cancel_left (c + d) c
      ((Matrix.isUnit_iff_isUnit_det _).mp hcd)
  have hMN : M * N = L := by
    simp [M, N, L, Matrix.fromBlocks_multiply, hA, hC]
  change normalizedPencilCoefficient L K = N
  apply hM.mul_left_cancel
  calc
    M * normalizedPencilCoefficient L K =
        (L + K) * normalizedPencilCoefficient L K := by rw [hsum]
    _ = L := by
      exact Matrix.mul_nonsing_inv_cancel_left (L + K) L
        ((Matrix.isUnit_iff_isUnit_det _).mp (hsum.symm ▸ hM))
    _ = M * N := hMN.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

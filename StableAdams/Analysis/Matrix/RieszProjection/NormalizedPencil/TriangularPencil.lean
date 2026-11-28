module

public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Explicit normalization of triangular affine pencils

A lower triangular affine pencil with a constant identity block has a
normalized coefficient with the original coefficient on the diagonal and
zero in the added block. The row-swapped shift pencil has an identity block
and the original coefficient on its diagonal. These are the matrix formulas
needed to combine triangular spectral homotopy with the zero and identity
spectral endpoint classes.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

private theorem normalizedPencilCoefficient_cancel'
    (a b : Matrix ι ι ℂ) (h : IsUnit (a + b)) :
    (a + b) * normalizedPencilCoefficient a b = a := by
  exact Matrix.mul_nonsing_inv_cancel_left (a + b) a
    ((Matrix.isUnit_iff_isUnit_det _).mp h)

/-- Normalize an affine lower block triangular pencil whose lower diagonal
is constant one. The off-diagonal block is allowed to be affine. -/
theorem normalizedPencilCoefficient_lower_constant_one
    (a b : Matrix ι ι ℂ) (u v : Matrix κ ι ℂ)
    (hab : IsUnit (a + b)) :
    normalizedPencilCoefficient
      (Matrix.fromBlocks a 0 u 0)
      (Matrix.fromBlocks b 0 v 1) =
    Matrix.fromBlocks (normalizedPencilCoefficient a b) 0
      (u - (u + v) * normalizedPencilCoefficient a b) 0 := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks a 0 u 0
  let K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks b 0 v 1
  let M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
    Matrix.fromBlocks (a + b) 0 (u + v) 1
  let A := normalizedPencilCoefficient a b
  let C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
    Matrix.fromBlocks A 0 (u - (u + v) * A) 0
  have hsum : L + K = M := by
    simp [L, K, M, Matrix.fromBlocks_add]
  have hM : IsUnit M := by
    change IsUnit (Matrix.fromBlocks (a + b) 0 (u + v) 1)
    exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hab, isUnit_one⟩
  have hA : (a + b) * A = a := normalizedPencilCoefficient_cancel' a b hab
  have hLC : M * C = L := by
    simp [M, C, L, Matrix.fromBlocks_multiply, hA]
  change normalizedPencilCoefficient L K = C
  apply hM.mul_left_cancel
  calc
    M * normalizedPencilCoefficient L K =
        (L + K) * normalizedPencilCoefficient L K := by rw [hsum]
    _ = L := normalizedPencilCoefficient_cancel' L K (hsum.symm ▸ hM)
    _ = M * C := hLC.symm

/-- When the lower-left block has only a linear term, the normalized
coefficient takes the padding formula from the finite block-pencil proof. -/
theorem normalizedPencilCoefficient_lower_padding
    (a b : Matrix ι ι ℂ) (u : Matrix κ ι ℂ)
    (hab : IsUnit (a + b)) :
    normalizedPencilCoefficient
      (Matrix.fromBlocks a 0 u 0)
      (Matrix.fromBlocks b 0 0 1) =
    Matrix.fromBlocks (normalizedPencilCoefficient a b) 0
      (u * (1 - normalizedPencilCoefficient a b)) 0 := by
  rw [normalizedPencilCoefficient_lower_constant_one a b u 0 hab]
  congr 1
  simp only [add_zero, Matrix.mul_sub, Matrix.mul_one]

/-- Normalization of the row-swapped shifted pencil gives an identity block
followed by the old normalized coefficient. -/
theorem normalizedPencilCoefficient_upper_shift
    (a b : Matrix ι ι ℂ) (u : Matrix κ ι ℂ)
    (hab : IsUnit (a + b)) :
    normalizedPencilCoefficient
      (Matrix.fromBlocks (-1 : Matrix κ κ ℂ) 0 0 a)
      (Matrix.fromBlocks 0 u 0 b) =
    Matrix.fromBlocks 1 (u * normalizedPencilCoefficient a b) 0
      (normalizedPencilCoefficient a b) := by
  let L : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ :=
    Matrix.fromBlocks (-1 : Matrix κ κ ℂ) 0 0 a
  let K : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ := Matrix.fromBlocks 0 u 0 b
  let M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ :=
    Matrix.fromBlocks (-1 : Matrix κ κ ℂ) u 0 (a + b)
  let A := normalizedPencilCoefficient a b
  let C : Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ := Matrix.fromBlocks 1 (u * A) 0 A
  have hsum : L + K = M := by
    simp [L, K, M, Matrix.fromBlocks_add]
  have hM : IsUnit M := by
    change IsUnit (Matrix.fromBlocks (-1 : Matrix κ κ ℂ) u 0 (a + b))
    exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_neg_one, hab⟩
  have hA : (a + b) * A = a := normalizedPencilCoefficient_cancel' a b hab
  have hLC : M * C = L := by
    simp [M, C, L, Matrix.fromBlocks_multiply, hA]
  change normalizedPencilCoefficient L K = C
  apply hM.mul_left_cancel
  calc
    M * normalizedPencilCoefficient L K =
        (L + K) * normalizedPencilCoefficient L K := by rw [hsum]
    _ = L := normalizedPencilCoefficient_cancel' L K (hsum.symm ▸ hM)
    _ = M * C := hLC.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

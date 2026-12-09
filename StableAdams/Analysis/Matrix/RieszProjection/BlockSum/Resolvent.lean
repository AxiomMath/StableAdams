module

public import StableAdams.Analysis.Matrix.Projection.Orthogonalization
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Matrix diagonal sums for spectral projection families

The canonical finite block sum preserves the algebraic operations used in
normalized resolvents and in Hermitian orthogonalization.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable {m n : ℕ}

theorem blockSum_one :
    blockSum (1 : Matrix (Fin m) (Fin m) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [blockSum, Matrix.fromBlocks_one]

theorem blockSum_add (A A' : Matrix (Fin m) (Fin m) ℂ)
    (B B' : Matrix (Fin n) (Fin n) ℂ) :
    blockSum (A + A') (B + B') = blockSum A B + blockSum A' B' := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [blockSum, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.add_apply]

theorem blockSum_sub (A A' : Matrix (Fin m) (Fin m) ℂ)
    (B B' : Matrix (Fin n) (Fin n) ℂ) :
    blockSum (A - A') (B - B') = blockSum A B - blockSum A' B' := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [blockSum, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.sub_apply]

theorem blockSum_smul (z : ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    blockSum (z • A) (z • B) = z • blockSum A B := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [blockSum, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.smul_apply]

/-- A canonical finite diagonal sum is invertible exactly when both blocks
are invertible. -/
theorem blockSum_isUnit_iff
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit (blockSum A B) ↔ IsUnit A ∧ IsUnit B := by
  simp [blockSum, Matrix.reindex]

/-- The inverse of an invertible finite diagonal sum is the diagonal sum
of the two inverses. -/
theorem blockSum_inv_of_isUnit
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    (blockSum A B)⁻¹ = blockSum A⁻¹ B⁻¹ := by
  rw [blockSum, Matrix.inv_reindex]
  rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A 0 B (iff_of_true hA hB)]
  simp [blockSum]

/-- A normalized pencil of a diagonal block sum is the diagonal sum of
the two normalized pencils. -/
theorem normalizedPencil_blockSum
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    1 + (z - 1) • blockSum A B =
      blockSum (1 + (z - 1) • A) (1 + (z - 1) • B) := by
  calc
    1 + (z - 1) • blockSum A B =
        blockSum (1 : Matrix (Fin m) (Fin m) ℂ)
          (1 : Matrix (Fin n) (Fin n) ℂ) +
          blockSum ((z - 1) • A) ((z - 1) • B) := by
            rw [blockSum_one, blockSum_smul]
    _ = blockSum (1 + (z - 1) • A)
          (1 + (z - 1) • B) := (blockSum_add _ _ _ _).symm

/-- The normalized resolvent integrand splits on an invertible diagonal
block pencil. -/
theorem normalizedPencil_resolvent_blockSum
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hA : IsUnit (1 + (z - 1) • A))
    (hB : IsUnit (1 + (z - 1) • B)) :
    (1 + (z - 1) • blockSum A B)⁻¹ * blockSum A B =
      blockSum ((1 + (z - 1) • A)⁻¹ * A)
        ((1 + (z - 1) • B)⁻¹ * B) := by
  rw [normalizedPencil_blockSum,
    blockSum_inv_of_isUnit _ _ hA hB, blockSum_mul_blockSum]

/-- Hermitian orthogonalization commutes with canonical finite diagonal
sums, even for arbitrary matrices before idempotence is imposed. -/
theorem orthogonalizedIdempotent_blockSum
    (Q : Matrix (Fin m) (Fin m) ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    orthogonalizedIdempotent (blockSum Q R) =
      blockSum (orthogonalizedIdempotent Q) (orthogonalizedIdempotent R) := by
  have hstar : (blockSum Q R)ᴴ = blockSum Qᴴ Rᴴ := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (star_blockSum Q R)
  have hstarSub : (blockSum (Q - Qᴴ) (R - Rᴴ))ᴴ =
      blockSum (Q - Qᴴ)ᴴ (R - Rᴴ)ᴴ := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (star_blockSum (Q - Qᴴ) (R - Rᴴ))
  have hden : idempotentOrthogonalDenominator (blockSum Q R) =
      blockSum (idempotentOrthogonalDenominator Q)
        (idempotentOrthogonalDenominator R) := by
    calc
      idempotentOrthogonalDenominator (blockSum Q R) =
          1 + blockSum (Q - Qᴴ) (R - Rᴴ) *
            (blockSum (Q - Qᴴ) (R - Rᴴ))ᴴ := by
              simp only [idempotentOrthogonalDenominator, hstar, ← blockSum_sub]
      _ = blockSum (idempotentOrthogonalDenominator Q)
          (idempotentOrthogonalDenominator R) := by
            rw [hstarSub, blockSum_mul_blockSum, ← blockSum_one, ← blockSum_add]
            rfl
  have hgram : blockSum Q R * (blockSum Q R)ᴴ =
      blockSum (Q * Qᴴ) (R * Rᴴ) := by
    rw [hstar, blockSum_mul_blockSum]
  change (idempotentOrthogonalDenominator (blockSum Q R))⁻¹ *
      (blockSum Q R * (blockSum Q R)ᴴ) =
    blockSum ((idempotentOrthogonalDenominator Q)⁻¹ * (Q * Qᴴ))
      ((idempotentOrthogonalDenominator R)⁻¹ * (R * Rᴴ))
  rw [hden, hgram, blockSum_inv_of_isUnit _ _
    (idempotentOrthogonalDenominator_isUnit Q)
    (idempotentOrthogonalDenominator_isUnit R), blockSum_mul_blockSum]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

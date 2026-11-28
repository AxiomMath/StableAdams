module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Polar normalization of finite block diagonal matrices

The positive square root of a block Gram matrix is the block sum of the
individual positive square roots. Consequently polar normalization commutes
with a block sum of invertible complex matrices, including identity-block
stabilization.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator

variable {m n : ℕ}

private theorem blockSum_nonneg
    {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockSum A B := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨blockSum C D, ?_⟩
  rw [star_blockSum, blockSum_mul_blockSum, ← hC, ← hD]

theorem polarSqrt_blockSum_gram
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    CFC.sqrt ((blockSum A B)ᴴ * blockSum A B) =
      blockSum (CFC.sqrt (Aᴴ * A)) (CFC.sqrt (Bᴴ * B)) := by
  have hstar : (blockSum A B)ᴴ = blockSum Aᴴ Bᴴ := by
    simpa only [Matrix.star_eq_conjTranspose] using (star_blockSum A B)
  have hA : 0 ≤ Aᴴ * A :=
    (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hB : 0 ≤ Bᴴ * B :=
    (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  apply CFC.sqrt_unique
  · rw [hstar, blockSum_mul_blockSum, blockSum_mul_blockSum,
      CFC.sqrt_mul_sqrt_self (Aᴴ * A) hA,
      CFC.sqrt_mul_sqrt_self (Bᴴ * B) hB]
  · exact blockSum_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)

private theorem blockSum_inv_of_isUnit
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    (blockSum A B)⁻¹ = blockSum A⁻¹ B⁻¹ := by
  rw [blockSum, Matrix.inv_reindex]
  rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A 0 B (iff_of_true hA hB)]
  simp [blockSum]

/-- The polar factor of an invertible diagonal sum is the sum of the
polar factors. -/
theorem polarUnitary_blockSum
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    polarUnitary (blockSum A B) =
      blockSum (polarUnitary A) (polarUnitary B) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hSunitA : IsUnit (CFC.sqrt (Aᴴ * A)) := polarSqrt_isUnit A hAdet
  have hSunitB : IsUnit (CFC.sqrt (Bᴴ * B)) := polarSqrt_isUnit B hBdet
  change blockSum A B * (CFC.sqrt ((blockSum A B)ᴴ * blockSum A B))⁻¹ =
    blockSum (A * (CFC.sqrt (Aᴴ * A))⁻¹)
      (B * (CFC.sqrt (Bᴴ * B))⁻¹)
  rw [polarSqrt_blockSum_gram,
    blockSum_inv_of_isUnit _ _ hSunitA hSunitB,
    blockSum_mul_blockSum]

/-- Polar normalization preserves a literal constant identity block. -/
theorem polarUnitary_blockSum_one
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A) :
    polarUnitary (blockSum A (1 : Matrix (Fin n) (Fin n) ℂ)) =
      blockSum (polarUnitary A) (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [polarUnitary_blockSum A 1 hA isUnit_one]
  simp [polarUnitary, CFC.sqrt_one]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

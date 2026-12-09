module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorTensorBlock
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorTensorUnitary
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The anchored positive projection loop is a stabilized ordinary loop

A constant unitary on the Bott factor and the exact finite factor shuffle
turn the positive loop of `P` tensored with the Bott anchor line into the
ordinary positive loop of `P`, plus an identity block.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

/-- The literal matrix comparison, including the fixed unitary conjugation
and the finite `n * 2` to `n + n` relabelling. -/
theorem positiveBottAnchorLoop_block (n : ℕ)
    (P : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    ((positiveBottAnchorTensorUnitary n).1 *
      (z • tensorMatrix P (bottProjection positiveBottAnchor.1) +
        (1 - tensorMatrix P (bottProjection positiveBottAnchor.1))) *
      (positiveBottAnchorTensorUnitary n).1ᴴ).submatrix
        (positiveBottAnchorBlockEquiv n)
        (positiveBottAnchorBlockEquiv n) =
      blockSum (z • P + (1 - P))
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let U := (positiveBottAnchorTensorUnitary n).1
  let Q := tensorMatrix P (bottProjection positiveBottAnchor.1)
  have hUU : U * Uᴴ = 1 := (positiveBottAnchorTensorUnitary n).2.2
  have hQ : U * Q * Uᴴ = tensorMatrix P positiveBottFirstProjection :=
    positiveBottAnchorTensorUnitary_conjugates n P
  have hconj : U * (z • Q + (1 - Q)) * Uᴴ =
      z • (U * Q * Uᴴ) + (1 - U * Q * Uᴴ) := by
    calc
      U * (z • Q + (1 - Q)) * Uᴴ =
          (z • (U * Q) + (U - U * Q)) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
      _ = z • (U * Q * Uᴴ) + (U * Uᴴ - U * Q * Uᴴ) := by
            rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]
      _ = z • (U * Q * Uᴴ) + (1 - U * Q * Uᴴ) := by rw [hUU]
  change (U * (z • Q + (1 - Q)) * Uᴴ).submatrix
      (positiveBottAnchorBlockEquiv n) (positiveBottAnchorBlockEquiv n) = _
  rw [hconj, hQ]
  simp only [Matrix.submatrix_add, Matrix.submatrix_sub,
    Matrix.submatrix_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Matrix.submatrix_one_equiv,
    positiveBottAnchorTensor_reindex_firstProjection]
  rw [← blockSum_smul, ← blockSum_one, ← blockSum_sub, ← blockSum_add]
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

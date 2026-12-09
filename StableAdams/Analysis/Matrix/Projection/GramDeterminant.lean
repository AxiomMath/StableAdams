module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A determinant test for stable line cancellation

An isometry on a rank-one column together with `n` standard columns has a
square Gram matrix with one nonzero scalar block and an identity block. Its
determinant cannot vanish. This elementary matrix fact will support the
winding obstruction to a stable trivialization of the Bott projection.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

/-- A square complex matrix whose Gram matrix is a positive-rank-one block
plus an identity block has nonzero determinant. -/
theorem det_ne_zero_of_gram_block {n : ℕ}
    {A : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ} {r : ℂ}
    (hgram : Aᴴ * A = Matrix.fromBlocks !![r] 0 0 1) (hr : r ≠ 0) :
    A.det ≠ 0 := by
  have hdet : (Aᴴ * A).det = r := by
    rw [hgram, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one_of]
    simp
  intro hzero
  apply hr
  calc
    r = (Aᴴ * A).det := hdet.symm
    _ = Aᴴ.det * A.det := Matrix.det_mul _ _
    _ = 0 := by rw [hzero, mul_zero]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

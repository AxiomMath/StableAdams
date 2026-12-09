module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
public import StableAdams.AlgebraicTopology.KTheory.BottClass.Projection
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.FullStabilizer
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Pointwise matrices of full-stabilized tensor projection equivalences

A continuous-function rectangular K₀ implementer becomes a continuous
complex rectangular matrix. Reindexing exposes the tensor projection and
full trivial blocks.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory
open scoped Matrix

/-- Pointwise evaluation and finite-sum reindexing of a full-stabilized
rectangular implementer. -/
noncomputable def tensorStableRectMatrix (m n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin (m + n)) C(SphereTwo, ℂ))
    (s : SphereTwo) : Matrix (Fin 1 ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  (rectangularEval s v).submatrix finSumFinEquiv finSumFinEquiv

/-- The pointwise rectangular matrix is continuous over the sphere. -/
theorem continuous_tensorStableRectMatrix (m n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin (m + n)) C(SphereTwo, ℂ)) :
    Continuous (tensorStableRectMatrix m n v) := by
  refine continuous_matrix fun i j => ?_
  change Continuous (fun s : SphereTwo =>
    v (finSumFinEquiv i) (finSumFinEquiv j) s)
  exact (v (finSumFinEquiv i) (finSumFinEquiv j)).continuous

private theorem eval_projection_full_cycle {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (n : ℕ) (s : SphereTwo) :
    rectangularEval s ((p.toCycle + Cycle.full (X := SphereTwo) n).proj) =
      blockSum (p s) (1 : Matrix (Fin n) (Fin n) ℂ) := by
  change (blockSum p.toMatrixSection
      (1 : Matrix (Fin n) (Fin n) C(SphereTwo, ℂ))).map
        (pointEvalCoeffHom s) = _
  rw [blockSum_map]
  congr 1
  exact Matrix.map_one _ (map_zero (pointEvalCoeffHom s)) (by rfl)

/-- The evaluated initial-projection identity is the block Gram equation
`P(s) ⊕ I_n`. -/
theorem tensorStableRectMatrix_gram {m : ℕ}
    (p : ProjectionFamily SphereTwo (Fin m)) (n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin (m + n)) C(SphereTwo, ℂ))
    (hv : vᴴ * v = (p.toCycle + Cycle.full (X := SphereTwo) n).proj)
    (s : SphereTwo) :
    (tensorStableRectMatrix m n v s)ᴴ * tensorStableRectMatrix m n v s =
      Matrix.fromBlocks (p s) 0 0 1 := by
  change vᴴ * v = blockSum p.toMatrixSection
    (1 : Matrix (Fin n) (Fin n) C(SphereTwo, ℂ)) at hv
  have hEval := congrArg (rectangularEval s) hv
  rw [rectangularEval_mul, rectangularEval_conjTranspose] at hEval
  have hEval' : (rectangularEval s v)ᴴ * rectangularEval s v =
      blockSum (p s) (1 : Matrix (Fin n) (Fin n) ℂ) :=
    hEval.trans (eval_projection_full_cycle p n s)
  calc
    (tensorStableRectMatrix m n v s)ᴴ * tensorStableRectMatrix m n v s =
        ((rectangularEval s v)ᴴ * rectangularEval s v).submatrix
          finSumFinEquiv finSumFinEquiv := by
      simp [tensorStableRectMatrix, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv]
    _ = (blockSum (p s) (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix
          finSumFinEquiv finSumFinEquiv := by rw [hEval']
    _ = Matrix.fromBlocks (p s) 0 0 1 := by
      simp [blockSum, Matrix.reindex_apply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

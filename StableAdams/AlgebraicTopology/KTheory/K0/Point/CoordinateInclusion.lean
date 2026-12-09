module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coordinate partial isometries for finite complex projections

A coordinate subset gives a rectangular inclusion matrix. Its Gram matrix is
identity and its range projection is diagonal membership in that subset.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix including the coordinate subspace indexed by `P`. -/
noncomputable def coordinateInclusion (P : ι → Prop) :
    Matrix ι {i : ι // P i} ℂ := by
  classical
  exact (1 : Matrix ι ι ℂ).submatrix id Subtype.val

/-- The coordinate inclusion is an isometry. -/
theorem coordinateInclusion_star_mul_self (P : ι → Prop) :
    (coordinateInclusion P)ᴴ * coordinateInclusion P = 1 := by
  classical
  unfold coordinateInclusion
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
      Subtype.val id Subtype.val Function.bijective_id,
    one_mul, Matrix.submatrix_one Subtype.val Subtype.val_injective]

/-- Its range projection selects exactly the chosen coordinates. -/
theorem coordinateInclusion_mul_star_self (P : ι → Prop) [DecidablePred P] :
    coordinateInclusion P * (coordinateInclusion P)ᴴ =
      Matrix.diagonal (fun i => if P i then (1 : ℂ) else 0) := by
  classical
  ext i j
  simp only [coordinateInclusion, Matrix.mul_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_one, Matrix.submatrix_apply, Matrix.diagonal_apply]
  change (∑ k : {i // P i}, (1 : Matrix ι ι ℂ) i k.1 *
    (1 : Matrix ι ι ℂ) k.1 j) = if i = j then (if P i then 1 else 0) else 0
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp)
    (fun k : ι => (1 : Matrix ι ι ℂ) i k * (1 : Matrix ι ι ℂ) k j)]
  by_cases hij : i = j
  · subst j
    by_cases hi : P i <;> simp [Matrix.one_apply, hi]
  · simp [Matrix.one_apply, hij]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

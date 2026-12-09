module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rectangular block sums of finite projection isomorphisms

Two continuous rectangular partial isometries combine into one finite
block partial isometry. The construction works for different source and
target ambient dimensions in each summand.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n r s : ℕ}
variable {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin r)}
variable {p' : ProjectionFamily X (Fin n)} {q' : ProjectionFamily X (Fin s)}

/-- Retype a partial isometry along equalities of its source and target
projection families while keeping its matrix-valued map unchanged. -/
def ofEq {p₂ : ProjectionFamily X (Fin m)} {q₂ : ProjectionFamily X (Fin r)}
    (e : ProjectionIso p q) (hp : p = p₂) (hq : q = q₂) :
    ProjectionIso p₂ q₂ where
  hom := e.hom
  continuous_hom := e.continuous_hom
  adjoint_mul x := by
    rw [← hp]
    exact e.adjoint_mul x
  mul_adjoint x := by
    rw [← hq]
    exact e.mul_adjoint x

@[simp] theorem ofEq_hom {p₂ : ProjectionFamily X (Fin m)}
    {q₂ : ProjectionFamily X (Fin r)}
    (e : ProjectionIso p q) (hp : p = p₂) (hq : q = q₂) (x : X) :
    (e.ofEq hp hq).hom x = e.hom x := rfl

/-- Combine two finite partial-isometry frames in orthogonal blocks,
allowing both ambient sizes to change. -/
def blockDirectSum (e : ProjectionIso p q) (f : ProjectionIso p' q') :
    ProjectionIso (p.blockDirectSum p') (q.blockDirectSum q') where
  hom x := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (e.hom x) 0 0 (f.hom x))
  continuous_hom := by
    refine continuous_matrix fun i j => ?_
    classical
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        simpa [Matrix.fromBlocks, hi, hj] using e.continuous_hom.matrix_elem a b
      | inr b =>
        simpa [Matrix.fromBlocks, hi, hj] using
          (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
    | inr a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        simpa [Matrix.fromBlocks, hi, hj] using
          (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
      | inr b =>
        simpa [Matrix.fromBlocks, hi, hj] using f.continuous_hom.matrix_elem a b
  adjoint_mul x := by
    rw [ProjectionFamily.blockDirectSum_apply]
    let A : Matrix (Fin r ⊕ Fin s) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks (e.hom x) 0 0 (f.hom x)
    have hA : Aᴴ * A = Matrix.fromBlocks (p x) 0 0 (p' x) := by
      simp [A, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, e.adjoint_mul x, f.adjoint_mul x]
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv A =
        blockSum (p x) (p' x)
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv A =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (p x) 0 0 (p' x))
    rw [← hA]
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
  mul_adjoint x := by
    rw [ProjectionFamily.blockDirectSum_apply]
    let A : Matrix (Fin r ⊕ Fin s) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks (e.hom x) 0 0 (f.hom x)
    have hA : A * Aᴴ = Matrix.fromBlocks (q x) 0 0 (q' x) := by
      simp [A, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, e.mul_adjoint x, f.mul_adjoint x]
    change Matrix.reindex finSumFinEquiv finSumFinEquiv A *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ =
        blockSum (q x) (q' x)
    change Matrix.reindex finSumFinEquiv finSumFinEquiv A *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (q x) 0 0 (q' x))
    rw [← hA]
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]

@[simp] theorem blockDirectSum_hom
    (e : ProjectionIso p q) (f : ProjectionIso p' q') (x : X) :
    (e.blockDirectSum f).hom x =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (e.hom x) 0 0 (f.hom x)) := rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

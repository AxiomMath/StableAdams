module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Reindexing finite complex projection families

This relabels an orthogonal projection family along a finite index
equivalence.  It is used to put a rectangular rotation on `Fin (m+n)`.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory

variable {X : Type*} [TopologicalSpace X]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reindex the two matrix axes of a projection family by the same finite
equivalence. -/
def ProjectionFamily.reindex (p : ProjectionFamily X ι)
    (e : κ ≃ ι) : ProjectionFamily X κ where
  toFun x := (p x).submatrix e e
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    exact p.continuous.matrix_elem (e i) (e j)
  isProjection x := by
    apply isStarProjection_iff'.mpr
    constructor
    · rw [Matrix.submatrix_mul_equiv]
      exact congrArg (fun M : Matrix ι ι ℂ => M.submatrix e e)
        (p.mul_self x)
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
      rw [← Matrix.star_eq_conjTranspose]
      exact congrArg (fun M : Matrix ι ι ℂ => M.submatrix e e)
        ((p.isStarProjection x).isSelfAdjoint.star_eq)

@[simp] theorem ProjectionFamily.reindex_apply (p : ProjectionFamily X ι)
    (e : κ ≃ ι) (x : X) :
    ProjectionFamily.reindex p e x = (p x).submatrix e e := rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

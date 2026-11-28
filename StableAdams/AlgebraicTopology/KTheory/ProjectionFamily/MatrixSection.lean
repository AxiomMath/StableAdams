module

/-
Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/CharClass/BundleBasic.lean (Apache License 2.0).
The source file has SHA256 bc13bfe1a364ae55ca2ab7a02636f0a5d4ec978cdcb1f6b0c7495b6464bafbc0.
-/
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
public import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
The matrix-of-continuous-functions and continuous-matrix-valued-function
presentations of a complex projection family coincide. This is the concrete
coefficient bridge needed before a Grothendieck K₀ construction can consume
projection families. No K₀, Bott, or Adams operation is constructed here.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Evaluate a matrix of continuous complex functions at a point. -/
noncomputable def matrixEval (x : X) (P : Matrix ι ι C(X, ℂ)) : Matrix ι ι ℂ :=
  P.map (ContinuousMap.evalStarAlgHom ℂ ℂ x)

@[simp]
theorem matrixEval_apply (x : X) (P : Matrix ι ι C(X, ℂ)) (i j : ι) :
    matrixEval x P i j = P i j x := rfl

@[simp]
theorem matrixEval_mul [Fintype ι] (x : X) (P Q : Matrix ι ι C(X, ℂ)) :
    matrixEval x (P * Q) = matrixEval x P * matrixEval x Q := by
  unfold matrixEval
  exact Matrix.map_mul

@[simp]
theorem matrixEval_star (x : X) (P : Matrix ι ι C(X, ℂ)) :
    matrixEval x (star P) = star (matrixEval x P) := by
  unfold matrixEval
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  exact Matrix.conjTranspose_map (ContinuousMap.evalStarAlgHom ℂ ℂ x)
    (fun z => map_star (ContinuousMap.evalStarAlgHom ℂ ℂ x) z)

/-- Pointwise evaluation detects equality of matrices of continuous functions. -/
theorem matrixEval_ext {P Q : Matrix ι ι C(X, ℂ)}
    (h : ∀ x, matrixEval x P = matrixEval x Q) : P = Q := by
  apply Matrix.ext
  intro i j
  apply ContinuousMap.ext
  intro x
  exact congrFun (congrFun (h x) i) j

/-- Evaluation of a projection in `Matrix ι ι C(X, ℂ)` is a complex projection. -/
theorem isStarProjection_matrixEval [Fintype ι] {P : Matrix ι ι C(X, ℂ)}
    (hP : IsStarProjection P) (x : X) : IsStarProjection (matrixEval x P) := by
  apply isStarProjection_iff'.mpr
  constructor
  · rw [← matrixEval_mul, hP.isIdempotentElem.eq]
  · rw [← matrixEval_star, hP.isSelfAdjoint.star_eq]

namespace ProjectionFamily

variable [Fintype ι]

/-- Read a continuous projection family as a matrix of continuous scalar
functions. -/
def toMatrixSection (p : ProjectionFamily X ι) : Matrix ι ι C(X, ℂ) :=
  Matrix.of fun i j => ⟨fun x => p x i j, p.continuous.matrix_elem i j⟩

@[simp]
theorem toMatrixSection_apply (p : ProjectionFamily X ι) (i j : ι) (x : X) :
    p.toMatrixSection i j x = p x i j := rfl

@[simp]
theorem matrixEval_toMatrixSection (p : ProjectionFamily X ι) (x : X) :
    matrixEval x p.toMatrixSection = p x := by
  ext i j
  rfl

/-- The matrix of scalar functions remains an orthogonal projection. -/
theorem isStarProjection_toMatrixSection (p : ProjectionFamily X ι) :
    IsStarProjection p.toMatrixSection := by
  apply isStarProjection_iff'.mpr
  constructor
  · apply matrixEval_ext
    intro x
    rw [matrixEval_mul, matrixEval_toMatrixSection]
    exact p.mul_self x
  · apply matrixEval_ext
    intro x
    rw [matrixEval_star, matrixEval_toMatrixSection]
    rw [Matrix.star_eq_conjTranspose]
    exact p.conjTranspose_eq x

/-- Read a projection over `C(X, ℂ)` as a continuous projection family. -/
noncomputable def ofMatrixSection (P : Matrix ι ι C(X, ℂ)) (hP : IsStarProjection P) :
    ProjectionFamily X ι where
  toFun x := matrixEval x P
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    exact (P i j).continuous
  isProjection x := isStarProjection_matrixEval hP x

@[simp]
theorem ofMatrixSection_apply (P : Matrix ι ι C(X, ℂ)) (hP : IsStarProjection P)
    (x : X) : ofMatrixSection P hP x = matrixEval x P := rfl

@[simp]
theorem ofMatrixSection_toMatrixSection (p : ProjectionFamily X ι) :
    ofMatrixSection p.toMatrixSection p.isStarProjection_toMatrixSection = p := by
  apply ProjectionFamily.ext
  intro x
  exact matrixEval_toMatrixSection p x

@[simp]
theorem toMatrixSection_ofMatrixSection (P : Matrix ι ι C(X, ℂ))
    (hP : IsStarProjection P) :
    (ofMatrixSection P hP).toMatrixSection = P := by
  apply matrixEval_ext
  intro x
  exact matrixEval_toMatrixSection (ofMatrixSection P hP) x |>.trans rfl

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

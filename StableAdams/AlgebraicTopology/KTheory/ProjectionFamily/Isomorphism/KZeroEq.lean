module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
A continuous rectangular partial isometry between projection families
produces equality of their stable K₀ classes, even when ambient dimensions
differ. This uses the rectangular criterion for projection cycles.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory

variable {X : Type*} [TopologicalSpace X]
variable {ι κ ρ : Type*}

/-- Pointwise evaluation of a rectangular matrix of continuous functions. -/
noncomputable def rectangularEval (x : X) (P : Matrix ι κ C(X, ℂ)) :
    Matrix ι κ ℂ := P.map (ContinuousMap.evalStarAlgHom ℂ ℂ x)

@[simp]
theorem rectangularEval_apply (x : X) (P : Matrix ι κ C(X, ℂ)) (i : ι) (j : κ) :
    rectangularEval x P i j = P i j x := rfl

@[simp]
theorem rectangularEval_mul [Fintype κ] (x : X) (P : Matrix ι κ C(X, ℂ))
    (Q : Matrix κ ρ C(X, ℂ)) :
    rectangularEval x (P * Q) = rectangularEval x P * rectangularEval x Q := by
  unfold rectangularEval
  exact Matrix.map_mul

@[simp]
theorem rectangularEval_conjTranspose (x : X) (P : Matrix ι κ C(X, ℂ)) :
    rectangularEval x Pᴴ = (rectangularEval x P)ᴴ := by
  unfold rectangularEval
  exact Matrix.conjTranspose_map (ContinuousMap.evalStarAlgHom ℂ ℂ x)
    (fun z => map_star (ContinuousMap.evalStarAlgHom ℂ ℂ x) z)

namespace ProjectionIso

variable {m n : ℕ}
variable {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}

/-- The continuous-function matrix of a rectangular partial isometry. -/
def toMatrixSection (e : ProjectionIso p q) : Matrix (Fin n) (Fin m) C(X, ℂ) :=
  Matrix.of fun i j => ⟨fun x => e.hom x i j, e.continuous_hom.matrix_elem i j⟩

@[simp]
theorem rectangularEval_toMatrixSection (e : ProjectionIso p q) (x : X) :
    rectangularEval x e.toMatrixSection = e.hom x := by
  ext i j
  rfl

/-- The family isomorphism becomes a rectangular Murray–von Neumann
implementer of its K₀ cycles. -/
theorem toCycle_rectMvN (e : ProjectionIso p q) :
    Cycle.RectMvN p.toCycle q.toCycle := by
  refine ⟨e.toMatrixSection, ?_, ?_⟩
  · apply matrixEval_ext
    intro x
    change rectangularEval x (e.toMatrixSectionᴴ * e.toMatrixSection) =
      rectangularEval x p.toMatrixSection
    rw [rectangularEval_mul, rectangularEval_conjTranspose,
      rectangularEval_toMatrixSection]
    rw [e.adjoint_mul x]
    exact (ProjectionFamily.matrixEval_toMatrixSection p x).symm
  · apply matrixEval_ext
    intro x
    change rectangularEval x (e.toMatrixSection * e.toMatrixSectionᴴ) =
      rectangularEval x q.toMatrixSection
    rw [rectangularEval_mul, rectangularEval_conjTranspose,
      rectangularEval_toMatrixSection]
    rw [e.mul_adjoint x]
    exact (ProjectionFamily.matrixEval_toMatrixSection q x).symm

/-- Isomorphic finite projection families have equal classes in projection
K₀, with no equal-size restriction. -/
theorem toKZero_eq (e : ProjectionIso p q) : p.toKZero = q.toKZero := by
  have hrel : Cycle.Rel p.toCycle q.toCycle :=
    Cycle.rel_of_rectMvN e.toCycle_rectMvN
  change KZero.mk p.toCycle = KZero.mk q.toCycle
  show Algebra.GrothendieckAddGroup.of (VMonoid.mk p.toCycle) =
    Algebra.GrothendieckAddGroup.of (VMonoid.mk q.toCycle)
  rw [VMonoid.mk_eq_mk_of_rel hrel]

end ProjectionIso

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

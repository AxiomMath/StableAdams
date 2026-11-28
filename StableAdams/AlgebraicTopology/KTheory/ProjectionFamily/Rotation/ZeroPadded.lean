module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Endpoints
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Rotation endpoints as actual zero-padded K₀ projection families

This identifies the endpoint matrices with the pre-existing finite-index
`leftPad` and `rightPad` families.  Those families have checked stable K₀
classes equal to their unpadded sources.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

private theorem matrixEval_blockSum (x : X)
    (P : Matrix (Fin m) (Fin m) C(X, ℂ))
    (Q : Matrix (Fin n) (Fin n) C(X, ℂ)) :
    matrixEval x (blockSum P Q) =
      blockSum (matrixEval x P) (matrixEval x Q) := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [matrixEval, blockSum, Matrix.reindex_apply, Matrix.fromBlocks]

/-- Block direct sum evaluates to the expected pointwise block matrix. -/
theorem ProjectionFamily.blockDirectSum_apply
    (p : ProjectionFamily X (Fin m)) (q : ProjectionFamily X (Fin n))
    (x : X) :
    p.blockDirectSum q x = blockSum (p x) (q x) := by
  calc
    p.blockDirectSum q x = matrixEval x (p.blockDirectSum q).toMatrixSection :=
      (ProjectionFamily.matrixEval_toMatrixSection (p.blockDirectSum q) x).symm
    _ = matrixEval x (blockSum p.toMatrixSection q.toMatrixSection) := by
      rw [ProjectionFamily.toMatrixSection_blockDirectSum]
    _ = blockSum (matrixEval x p.toMatrixSection)
        (matrixEval x q.toMatrixSection) := matrixEval_blockSum x _ _
    _ = blockSum (p x) (q x) := by
      rw [ProjectionFamily.matrixEval_toMatrixSection,
        ProjectionFamily.matrixEval_toMatrixSection]

/-- The first zero-padded family evaluates to `p ⊞ 0`. -/
theorem ProjectionFamily.leftPad_apply
    (p : ProjectionFamily X (Fin m)) (n : ℕ) (x : X) :
    p.leftPad n x = blockSum (p x) (0 : Matrix (Fin n) (Fin n) ℂ) := by
  change p.blockDirectSum (ProjectionFamily.zero X (Fin n)) x = _
  rw [ProjectionFamily.blockDirectSum_apply]
  rfl

/-- The second zero-padded family evaluates to `0 ⊞ q`. -/
theorem ProjectionFamily.rightPad_apply
    (m : ℕ) (q : ProjectionFamily X (Fin n)) (x : X) :
    ProjectionFamily.rightPad m q x =
      blockSum (0 : Matrix (Fin m) (Fin m) ℂ) (q x) := by
  change (ProjectionFamily.zero X (Fin m)).blockDirectSum q x = _
  rw [ProjectionFamily.blockDirectSum_apply]
  rfl

/-- The rotation starts at the existing zero-padded source family. -/
theorem rotationFamily_zero_eq_leftPad
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) (x : X) :
    rotationFamily e (x, 0) = p.leftPad n x := by
  rw [rotationFamily_zero, ProjectionFamily.leftPad_apply]

/-- The rotation ends at the existing zero-padded target family. -/
theorem rotationFamily_one_eq_rightPad
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) (x : X) :
    rotationFamily e (x, 1) = ProjectionFamily.rightPad m q x := by
  rw [rotationFamily_one, ProjectionFamily.rightPad_apply]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

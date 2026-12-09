module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilPath
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.StabilizationBlockSum
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Aligned polynomial stable-pencil clutching

A second constant finite index renaming puts the polynomial in the first
matrix block and the identity recurrence part in the second. The continuous
invertible stable-pencil path can use this renaming without changing its
matrix-level homotopy argument.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance stablePencilAlignedMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- The permutation from the canonical finite index of the old path to
aligned leading-block coordinates. -/
def stablePencilAlignedFinEquiv (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    stablePencilFinIndex X b ≃
      Fin (Fintype.card ι + matrixPolynomialDegreeBound X b * Fintype.card ι) :=
  (stablePencilFinEquiv X b).symm.trans
    (stabilizedFinBlockEquiv (matrixPolynomialDegreeBound X b) ι)

/-- The checked path, after a constant finite reindexing that separates its
leading polynomial block from the identity recurrence block. -/
def matrixPolynomialStablePencilAlignedPath
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix
        (Fin (Fintype.card ι + matrixPolynomialDegreeBound X b * Fintype.card ι))
        (Fin (Fintype.card ι + matrixPolynomialDegreeBound X b * Fintype.card ι))
        ℂ) := by
  let e := stablePencilAlignedFinEquiv X b
  refine ⟨fun p => Matrix.reindex e e (matrixPolynomialStablePencilFinPath X b p), ?_⟩
  apply continuous_matrix
  intro i j
  change Continuous (fun p => matrixPolynomialStablePencilFinPath X b p
    (e.symm i) (e.symm j))
  exact (matrixPolynomialStablePencilFinPath X b).continuous.matrix_elem _ _

@[simp] theorem matrixPolynomialStablePencilAlignedPath_apply
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    matrixPolynomialStablePencilAlignedPath X b p =
      Matrix.reindex (stablePencilAlignedFinEquiv X b)
        (stablePencilAlignedFinEquiv X b)
        (matrixPolynomialStablePencilFinPath X b p) := rfl

/-- The aligned path remains pointwise invertible on the circle. -/
theorem matrixPolynomialStablePencilAlignedPath_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    IsUnit (matrixPolynomialStablePencilAlignedPath X b p) := by
  change IsUnit (Matrix.reindex (stablePencilAlignedFinEquiv X b)
    (stablePencilAlignedFinEquiv X b)
      (matrixPolynomialStablePencilFinPath X b p))
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [Matrix.det_reindex_self]
  exact (Matrix.isUnit_iff_isUnit_det _).1
    (matrixPolynomialStablePencilFinPath_isUnit X b hb p)

private theorem reindex_aligned_reindex_old
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (M : Matrix (stablePencilBlockIndex X b) (stablePencilBlockIndex X b) ℂ) :
    Matrix.reindex (stablePencilAlignedFinEquiv X b)
        (stablePencilAlignedFinEquiv X b)
        (Matrix.reindex (stablePencilFinEquiv X b)
          (stablePencilFinEquiv X b) M) =
      Matrix.reindex (stabilizedFinBlockEquiv (matrixPolynomialDegreeBound X b) ι)
        (stabilizedFinBlockEquiv (matrixPolynomialDegreeBound X b) ι) M := by
  ext i j
  simp [Matrix.reindex_apply, stablePencilAlignedFinEquiv]

/-- At time zero, the reindexed path is exactly the original finite
polynomial plus a full identity block. -/
theorem matrixPolynomialStablePencilAlignedPath_zero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (x : X) (u : CircleOne) :
    matrixPolynomialStablePencilAlignedPath X b ((x, ⟨0, by norm_num⟩), u) =
      blockSum
        (Matrix.reindex (stabilizedFinHeadEquiv ι)
          (stabilizedFinHeadEquiv ι)
          (matrixPolynomialCircleEval X b
            (x, complexCircleToCircleOne.symm u)))
        (1 : Matrix
          (Fin (matrixPolynomialDegreeBound X b * Fintype.card ι))
          (Fin (matrixPolynomialDegreeBound X b * Fintype.card ι)) ℂ) := by
  rw [matrixPolynomialStablePencilAlignedPath_apply,
    matrixPolynomialStablePencilFinPath_zero,
    reindex_aligned_reindex_old]
  rw [finiteMatrixPolynomialStabilized_finBlockSum]
  congr 1
  rw [matrixPolynomialCircleEval_eq_complexEval,
    matrixPolynomialComplexEval_eq_finite]

variable [LocallyCompactSpace X] [CompactSpace X]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

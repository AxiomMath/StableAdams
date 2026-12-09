module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.StabilizationFamily
public import StableAdams.Topology.Circle.EuclideanSphere
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A polynomial stable-pencil path as a finite polar clutch homotopy

This reindexes and rebrackets the checked continuous invertible stable-pencil
path so that the finite polar clutch homotopy theorem applies to it.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open scoped Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance stablePencilPolarMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- The index of the companion block pencil before canonical finite renaming. -/
abbrev stablePencilBlockIndex (b : ℕ →₀ C(X, Matrix ι ι ℂ)) : Type :=
  Fin (matrixPolynomialDegreeBound X b + 1) × ι

/-- The companion block pencil's canonical finite index. -/
abbrev stablePencilFinIndex (b : ℕ →₀ C(X, Matrix ι ι ℂ)) : Type :=
  Fin (Fintype.card (stablePencilBlockIndex X b))

/-- Canonical finite reindexing for the whole stable-pencil homotopy. -/
def stablePencilFinEquiv (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    stablePencilBlockIndex X b ≃ stablePencilFinIndex X b :=
  Fintype.equivFin _

/-- The stable-pencil matrix path, jointly rebracketed and reindexed for
polar clutching on the literal equatorial one-sphere. -/
def matrixPolynomialStablePencilFinPath
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (stablePencilFinIndex X b) (stablePencilFinIndex X b) ℂ) := by
  refine ⟨fun p =>
    Matrix.reindex (stablePencilFinEquiv X b) (stablePencilFinEquiv X b)
      (matrixPolynomialBlockPencilHomotopyCircle X b
        ((p.1.1, complexCircleToCircleOne.symm p.2), p.1.2)), ?_⟩
  apply continuous_matrix
  intro i j
  change Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
    finiteMatrixBlockPencilHomotopy
      (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1.1)
      (p.1.2.val : ℂ)
      ((complexCircleToCircleOne.symm p.2 : Circle) : ℂ)
      ((stablePencilFinEquiv X b).symm i)
      ((stablePencilFinEquiv X b).symm j))
  unfold finiteMatrixBlockPencilHomotopy finiteMatrixBlockPencil
    finiteMatrixBlockPencilHomotopyCoefficients
    finiteMatrixPolynomialEval finiteMatrixPolynomialTailEval
  split_ifs <;> fun_prop

@[simp] theorem matrixPolynomialStablePencilFinPath_apply
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    matrixPolynomialStablePencilFinPath X b p =
      Matrix.reindex (stablePencilFinEquiv X b) (stablePencilFinEquiv X b)
        (matrixPolynomialBlockPencilHomotopyCircle X b
          ((p.1.1, complexCircleToCircleOne.symm p.2), p.1.2)) := by
  rfl

/-- Every reindexed path matrix is invertible when the polynomial is
invertible on the circle. -/
theorem matrixPolynomialStablePencilFinPath_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    IsUnit (matrixPolynomialStablePencilFinPath X b p) := by
  let e := stablePencilFinEquiv X b
  have h := matrixPolynomialBlockPencilHomotopyCircle_isUnit X b hb
    ((p.1.1, complexCircleToCircleOne.symm p.2), p.1.2)
  change IsUnit (Matrix.reindex e e
    (matrixPolynomialBlockPencilHomotopyCircle X b
      ((p.1.1, complexCircleToCircleOne.symm p.2), p.1.2)))
  simpa only [Matrix.reindex_apply] using
    (Matrix.isUnit_submatrix_equiv
      (A := matrixPolynomialBlockPencilHomotopyCircle X b
        ((p.1.1, complexCircleToCircleOne.symm p.2), p.1.2))
      e.symm e.symm).mpr h

/-- The zero endpoint is exactly the stabilized polynomial, up to the
canonical finite reindexing and the circle homeomorphism. -/
theorem matrixPolynomialStablePencilFinPath_zero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (x : X) (u : CircleOne) :
    matrixPolynomialStablePencilFinPath X b
      ((x, ⟨0, by norm_num⟩), u) =
      Matrix.reindex (stablePencilFinEquiv X b) (stablePencilFinEquiv X b)
        (finiteMatrixPolynomialStabilized
          (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val x)
          ((complexCircleToCircleOne.symm u : Circle) : ℂ)) := by
  change Matrix.reindex (stablePencilFinEquiv X b) (stablePencilFinEquiv X b)
      (matrixPolynomialBlockPencilHomotopyCircle X b
        ((x, complexCircleToCircleOne.symm u), ⟨0, by norm_num⟩)) = _
  rw [matrixPolynomialBlockPencilHomotopyCircle_zero]

/-- The one endpoint is exactly the companion pencil, up to the canonical
finite reindexing and the circle homeomorphism. -/
theorem matrixPolynomialStablePencilFinPath_one
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (x : X) (u : CircleOne) :
    matrixPolynomialStablePencilFinPath X b
      ((x, ⟨1, by norm_num⟩), u) =
      Matrix.reindex (stablePencilFinEquiv X b) (stablePencilFinEquiv X b)
        (matrixPolynomialBlockPencilCircle X b
          (x, complexCircleToCircleOne.symm u)) := by
  change Matrix.reindex (stablePencilFinEquiv X b) (stablePencilFinEquiv X b)
      (matrixPolynomialBlockPencilHomotopyCircle X b
        ((x, complexCircleToCircleOne.symm u), ⟨1, by norm_num⟩)) = _
  rw [matrixPolynomialBlockPencilHomotopyCircle_one]

variable [LocallyCompactSpace X] [CompactSpace X]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

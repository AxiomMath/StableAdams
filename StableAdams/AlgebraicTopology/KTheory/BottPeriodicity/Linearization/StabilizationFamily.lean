module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.Stabilization
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Linearization.BlockPencilFamily
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open scoped Matrix.Norms.Operator
noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance stablePencilCoefficientMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

local instance stableBlockMatrixTopology (d : ℕ) : TopologicalSpace
    (Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) ℂ)).toUniformSpace.toTopologicalSpace

/-- A parameterized path from the stabilized original polynomial to the
finite block pencil. The path is continuous in x,t,z. -/
def matrixPolynomialBlockPencilHomotopyComplex
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X × (ℂ × ℂ), Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  ⟨fun p => finiteMatrixBlockPencilHomotopy
    (fun j => b j.val p.1) p.2.1 p.2.2,
   continuous_matrix fun r c => by
     unfold finiteMatrixBlockPencilHomotopy finiteMatrixBlockPencil
       finiteMatrixBlockPencilHomotopyCoefficients
       finiteMatrixPolynomialEval finiteMatrixPolynomialTailEval
     split_ifs <;> fun_prop⟩

/-- The polynomial Schur complement of every member of the continuous path
is the original polynomial evaluated at z. -/
theorem matrixPolynomialBlockPencilHomotopyComplex_isUnit_iff
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × (ℂ × ℂ)) :
    IsUnit (matrixPolynomialBlockPencilHomotopyComplex X b p) ↔
      IsUnit (matrixPolynomialComplexEval X b (p.1, p.2.2)) := by
  change IsUnit (finiteMatrixBlockPencilHomotopy
    (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1)
    p.2.1 p.2.2) ↔ _
  rw [finiteMatrixBlockPencilHomotopy_isUnit_iff]
  exact (matrixPolynomialComplexEval_eq_finite X b (p.1, p.2.2)).symm ▸ Iff.rfl

/-- The continuous path begins at a stabilization of the polynomial. -/
theorem matrixPolynomialBlockPencilHomotopyComplex_zero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (x : X) (z : ℂ) :
    matrixPolynomialBlockPencilHomotopyComplex X b (x, (0, z)) =
      finiteMatrixPolynomialStabilized
        (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val x) z := by
  exact finiteMatrixBlockPencilHomotopy_zero _ z

/-- The continuous path ends at the exact arbitrary-degree block pencil. -/
theorem matrixPolynomialBlockPencilHomotopyComplex_one
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (x : X) (z : ℂ) :
    matrixPolynomialBlockPencilHomotopyComplex X b (x, (1, z)) =
      matrixPolynomialBlockPencilComplex X b (x, z) := by
  exact finiteMatrixBlockPencilHomotopy_one _ z

/-- If the original polynomial is invertible on the circle, every stage of
the continuous pencil homotopy remains invertible there, even for complex t. -/
theorem matrixPolynomialBlockPencilHomotopyComplex_circle_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (x : X) (t : ℂ) (z : Circle) :
    IsUnit (matrixPolynomialBlockPencilHomotopyComplex X b
      (x, (t, (z : ℂ)))) := by
  apply (matrixPolynomialBlockPencilHomotopyComplex_isUnit_iff X b _).mpr
  change IsUnit (matrixPolynomialComplexEval X b (x, (z : ℂ)))
  simpa only [matrixPolynomialCircleEval_eq_complexEval] using hb (x, z)

/-- Restrict the complex-parameter path to the unit circle and real unit
interval. This is the continuous finite matrix clutching homotopy. -/
def matrixPolynomialBlockPencilHomotopyCircle
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C((X × Circle) × Set.Icc (0 : ℝ) 1, Matrix
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) ℂ) :=
  ⟨fun p => matrixPolynomialBlockPencilHomotopyComplex X b
      (p.1.1, ((p.2.val : ℂ), (p.1.2 : ℂ))),
    (matrixPolynomialBlockPencilHomotopyComplex X b).continuous.comp (by fun_prop)⟩

/-- The continuous interval homotopy begins at the stabilized polynomial. -/
theorem matrixPolynomialBlockPencilHomotopyCircle_zero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    matrixPolynomialBlockPencilHomotopyCircle X b
      (p, ⟨0, by simp⟩) =
      finiteMatrixPolynomialStabilized
        (fun j : Fin (matrixPolynomialDegreeBound X b + 1) => b j.val p.1)
        (p.2 : ℂ) := by
  exact matrixPolynomialBlockPencilHomotopyComplex_zero X b p.1 (p.2 : ℂ)

/-- The continuous interval homotopy ends at the actual block pencil. -/
theorem matrixPolynomialBlockPencilHomotopyCircle_one
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    matrixPolynomialBlockPencilHomotopyCircle X b
      (p, ⟨1, by simp⟩) =
      matrixPolynomialBlockPencilCircle X b p := by
  exact matrixPolynomialBlockPencilHomotopyComplex_one X b p.1 (p.2 : ℂ)

/-- Every stage of the real interval clutching homotopy is invertible. -/
theorem matrixPolynomialBlockPencilHomotopyCircle_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : (X × Circle) × Set.Icc (0 : ℝ) 1) :
    IsUnit (matrixPolynomialBlockPencilHomotopyCircle X b p) := by
  exact matrixPolynomialBlockPencilHomotopyComplex_circle_isUnit
    X b hb p.1.1 (p.2.val : ℂ) p.1.2

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

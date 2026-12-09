module

public import StableAdams.Analysis.Matrix.PolarDecomposition.ParametrizedDeformation
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.UnitaryLeftGauge
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Removing an invertible constant factor from an adjointed matrix clutch

The positive polar interpolation connects a circle-independent invertible
factor to its unitary polar factor. A lower-hemisphere frame change removes
the latter from the actual adjointed clutch projection.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix Matrix.Norms.L2Operator

variable {X : Type} [TopologicalSpace X]
variable {n : ℕ}

/-- The polar factor commutes with left multiplication by a unitary matrix. -/
theorem polarUnitary_unitary_mul
    (R : UnitaryMatrices n) (T : Matrix (Fin n) (Fin n) ℂ) :
    polarUnitary (R.1 * T) = R.1 * polarUnitary T := by
  have hGram : (R.1 * T)ᴴ * (R.1 * T) = Tᴴ * T := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.1ᴴ R.1 T, R.2.1, Matrix.one_mul]
  simp only [polarUnitary, hGram, Matrix.mul_assoc]

/-- Multiply an invertible loop by the polar deformation of a matrix that
depends only on the external parameter. -/
def matrixLeftConstantPolarLoopPath
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) (hC : ∀ x, IsUnit (C x))
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ)) :
    C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨fun p => matrixConstantPolarBlend C hC p.1 *
    matrixLoopOnCircleOne F (p.1.1, p.2), ?_⟩
  have hleft : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      matrixConstantPolarBlend C hC p.1) :=
    (matrixConstantPolarBlend C hC).continuous.comp continuous_fst
  have hright : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      matrixLoopOnCircleOne F (p.1.1, p.2)) :=
    (matrixLoopOnCircleOne F).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact hleft.matrix_mul hright

@[simp] theorem matrixLeftConstantPolarLoopPath_apply
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) (hC : ∀ x, IsUnit (C x))
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    matrixLeftConstantPolarLoopPath C hC F p =
      matrixConstantPolarBlend C hC p.1 *
        matrixLoopOnCircleOne F (p.1.1, p.2) := rfl

/-- The whole loop interpolation remains invertible. -/
theorem matrixLeftConstantPolarLoopPath_isUnit
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) (hC : ∀ x, IsUnit (C x))
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    IsUnit (matrixLeftConstantPolarLoopPath C hC F p) := by
  rw [matrixLeftConstantPolarLoopPath_apply]
  exact (matrixConstantPolarBlend_isUnit C hC p.1).mul
    (matrixLoopOnCircleOne_isUnit F hF (p.1.1, p.2))

@[simp] theorem matrixLeftConstantPolarLoopPath_zero
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) (hC : ∀ x, IsUnit (C x))
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (x : X) (u : CircleOne) :
    matrixLeftConstantPolarLoopPath C hC F
      ((x, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), u) =
      C x * matrixLoopOnCircleOne F (x, u) := by
  rw [matrixLeftConstantPolarLoopPath_apply, matrixConstantPolarBlend_zero]

@[simp] theorem matrixLeftConstantPolarLoopPath_one
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) (hC : ∀ x, IsUnit (C x))
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (x : X) (u : CircleOne) :
    matrixLeftConstantPolarLoopPath C hC F
      ((x, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), u) =
      polarUnitary (C x) * matrixLoopOnCircleOne F (x, u) := by
  rw [matrixLeftConstantPolarLoopPath_apply, matrixConstantPolarBlend_one]

variable [LocallyCompactSpace X] [CompactSpace X]

/-- Multiplication by a circle-independent invertible matrix family leaves
the reduced adjointed polar clutch K₀ class unchanged. -/
theorem matrixLoopPolar_leftConstant_toKZero
    (C : C(X, Matrix (Fin n) (Fin n) ℂ)) (hC : ∀ x, IsUnit (C x))
    (F CF : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p))
    (hCF : ∀ p, CF p = C p.1 * F p)
    (hCFunit : ∀ p, IsUnit (CF p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (matrixLoopPolarOnCircleOne CF hCFunit))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (matrixLoopPolarOnCircleOne F hF))).toKZero := by
  let H := matrixLeftConstantPolarLoopPath C hC F
  have hH : ∀ p, IsUnit (H p) :=
    matrixLeftConstantPolarLoopPath_isUnit C hC F hF
  let R : C(X, UnitaryMatrices n) := polarUnitaryMatrixFamily C hC
  let U : C(X × CircleOne, UnitaryMatrices n) := matrixLoopPolarOnCircleOne F hF
  have hzero :
      parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily H hH)
        (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
      matrixLoopPolarOnCircleOne CF hCFunit := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change polarUnitary
      (H ((p.1, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
      polarUnitary (matrixLoopOnCircleOne CF p)
    rw [matrixLeftConstantPolarLoopPath_zero]
    congr 1
    exact (hCF (p.1, complexCircleToCircleOne.symm p.2)).symm
  have hone :
      parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily H hH)
        (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
      parametricUnitaryLeftParameterMul R U := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change polarUnitary
      (H ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
      (R p.1).1 * (U p).1
    rw [matrixLeftConstantPolarLoopPath_one]
    exact polarUnitary_unitary_mul (R p.1)
      (matrixLoopOnCircleOne F p)
  have hpath := invertibleMatrixLoopSphereProjection_adjoint_toKZero_homotopy H hH
  rw [hzero, hone] at hpath
  exact hpath.trans
    (parametricLoopSphereProjection_adjoint_leftParameterUnitary_toKZero R U)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.PolarNormalization
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ConstantEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Reindexing actual adjointed parametric clutch projections

A simultaneous finite reindex of a unitary loop is conjugation by a fixed
rectangular permutation matrix.  The same reindex commutes with the polar
factor of an invertible complex matrix.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {m n : ℕ}

/-- The rectangular unitary matrix implementing a finite-axis equivalence. -/
def finiteReindexUnitary (e : Fin m ≃ Fin n) :
    Matrix (Fin n) (Fin m) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ).submatrix e.symm (Equiv.refl _)

private theorem finiteReindexUnitary_adjoint_mul (e : Fin m ≃ Fin n) :
    (finiteReindexUnitary e)ᴴ * finiteReindexUnitary e = 1 := by
  unfold finiteReindexUnitary
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simp

private theorem finiteReindexUnitary_mul_adjoint (e : Fin m ≃ Fin n) :
    finiteReindexUnitary e * (finiteReindexUnitary e)ᴴ = 1 := by
  unfold finiteReindexUnitary
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simp

/-- A simultaneous reindex is literal conjugation by the rectangular
permutation unitary. -/
theorem finiteReindexUnitary_conjugate (e : Fin m ≃ Fin n)
    (T : Matrix (Fin m) (Fin m) ℂ) :
    finiteReindexUnitary e * T * (finiteReindexUnitary e)ᴴ =
      Matrix.reindex e e T := by
  unfold finiteReindexUnitary
  rw [Matrix.conjTranspose_submatrix]
  have h₁ : (1 : Matrix (Fin m) (Fin m) ℂ).submatrix e.symm (Equiv.refl _) * T =
      ((1 : Matrix (Fin m) (Fin m) ℂ) * T).submatrix e.symm (Equiv.refl _) := by
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv (1 : Matrix (Fin m) (Fin m) ℂ) T
        e.symm (Equiv.refl _) (Equiv.refl _))
  rw [h₁, Matrix.submatrix_mul_equiv]
  simp [Matrix.reindex_apply]

/-- Polar normalization commutes with simultaneous finite-axis reindexing.
The proof uses uniqueness of the nonnegative matrix square root. -/
theorem polarUnitary_reindex (e : Fin m ≃ Fin n)
    (T : Matrix (Fin m) (Fin m) ℂ) :
    polarUnitary (Matrix.reindex e e T) =
      Matrix.reindex e e (polarUnitary T) := by
  have hGram : (Matrix.reindex e e T)ᴴ * Matrix.reindex e e T =
      Matrix.reindex e e (Tᴴ * T) := by
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul_equiv Tᴴ T e.symm e.symm e.symm)
  have hG : 0 ≤ Tᴴ * T :=
    (Matrix.posSemidef_conjTranspose_mul_self T).nonneg
  have hS : CFC.sqrt ((Matrix.reindex e e T)ᴴ * Matrix.reindex e e T) =
      Matrix.reindex e e (CFC.sqrt (Tᴴ * T)) := by
    rw [hGram]
    apply CFC.sqrt_unique
    · simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv]
      exact congrArg (fun M : Matrix (Fin m) (Fin m) ℂ =>
        M.submatrix e.symm e.symm)
          (CFC.sqrt_mul_sqrt_self (Tᴴ * T) hG)
    · exact ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Tᴴ * T))).submatrix
        e.symm).nonneg
  unfold polarUnitary
  rw [hS, Matrix.inv_reindex]
  simpa only [Matrix.reindex_apply] using
    (Matrix.submatrix_mul_equiv T (CFC.sqrt (Tᴴ * T))⁻¹
      e.symm e.symm e.symm)

variable {Y : Type} [TopologicalSpace Y]

/-- The pointwise simultaneous reindex of a continuous finite matrix family. -/
def finiteReindexedMatrixFamily (e : Fin m ≃ Fin n)
    (A : C(Y, Matrix (Fin m) (Fin m) ℂ)) :
    C(Y, Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun y => Matrix.reindex e e (A y), by
    apply continuous_matrix
    intro i j
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply] using
      A.continuous.matrix_elem (e.symm i) (e.symm j)⟩

/-- Invertibility survives simultaneous finite reindexing. -/
theorem finiteReindexedMatrixFamily_isUnit (e : Fin m ≃ Fin n)
    (A : C(Y, Matrix (Fin m) (Fin m) ℂ))
    (hA : ∀ y, IsUnit (A y)) (y : Y) :
    IsUnit (finiteReindexedMatrixFamily e A y) := by
  change IsUnit (Matrix.reindex e e (A y))
  simpa only [Matrix.reindex_apply] using
    (Matrix.isUnit_submatrix_equiv (A := A y) e.symm e.symm).mpr (hA y)

/-- The polar unitary of a reindexed continuous family is the reindex of
its original polar unitary, at every parameter. -/
theorem polarUnitaryMatrixFamily_reindex_apply (e : Fin m ≃ Fin n)
    (A : C(Y, Matrix (Fin m) (Fin m) ℂ))
    (hA : ∀ y, IsUnit (A y)) (y : Y) :
    ((HemisphereStable.polarUnitaryMatrixFamily
      (finiteReindexedMatrixFamily e A)
      (finiteReindexedMatrixFamily_isUnit e A hA) y : HemisphereStable.UnitaryMatrices n) :
        Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindex e e
        ((HemisphereStable.polarUnitaryMatrixFamily A hA y : HemisphereStable.UnitaryMatrices m) :
          Matrix (Fin m) (Fin m) ℂ) := by
  change polarUnitary (Matrix.reindex e e (A y)) =
    Matrix.reindex e e (polarUnitary (A y))
  exact polarUnitary_reindex e (A y)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {m n : ℕ}

/-- Simultaneously reindexing the finite unitary transition preserves the
K₀ class of the actual adjointed parametric sphere clutch projection. -/
theorem parametricLoopSphereProjection_adjoint_reindex_toKZero
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n))
    (e : Fin m ≃ Fin n)
    (hV : ∀ p : X × CircleOne,
      (V p).1 = Matrix.reindex e e (U p).1) :
    (parametricLoopSphereProjection (parametricUnitaryAdjointLoop V)).toKZero =
      (parametricLoopSphereProjection (parametricUnitaryAdjointLoop U)).toKZero := by
  symm
  apply parametricLoopSphereProjection_adjoint_constantEquivalence_toKZero
    U V (finiteReindexUnitary e)
    (finiteReindexUnitary_adjoint_mul e)
    (finiteReindexUnitary_mul_adjoint e)
  intro p
  rw [hV p]
  exact (finiteReindexUnitary_conjugate e (U p).1).symm

/-- Exact polar-loop endpoint form, for an arbitrary jointly continuous
invertible matrix loop. -/
theorem parametricLoopSphereProjection_adjoint_polar_reindex_toKZero
    (A : C(X × CircleOne, Matrix (Fin m) (Fin m) ℂ))
    (hA : ∀ p, IsUnit (A p)) (e : Fin m ≃ Fin n) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (polarUnitaryMatrixFamily
          (finiteReindexedMatrixFamily e A)
          (finiteReindexedMatrixFamily_isUnit e A hA)))).toKZero =
      (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop
          (polarUnitaryMatrixFamily A hA))).toKZero := by
  apply parametricLoopSphereProjection_adjoint_reindex_toKZero
    (polarUnitaryMatrixFamily A hA)
    (polarUnitaryMatrixFamily
      (finiteReindexedMatrixFamily e A)
      (finiteReindexedMatrixFamily_isUnit e A hA)) e
  exact polarUnitaryMatrixFamily_reindex_apply e A hA

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

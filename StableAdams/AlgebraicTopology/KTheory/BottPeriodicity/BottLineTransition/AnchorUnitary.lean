module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchoredLineFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A fixed unitary completion of the Bott anchor row

The Bott line row at complex equator coordinate one is completed to a
constant two-by-two unitary matrix. Conjugation by that matrix carries the
actual anchor projection to the first coordinate projection.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix

private def unitaryOfRow (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; -star b, star a]

private theorem unitaryOfRow_adjoint_mul (a b : ℂ)
    (h : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1) :
    (unitaryOfRow a b)ᴴ * unitaryOfRow a b = 1 := by
  have h₁ : (starRingEnd ℂ) a * a + b * (starRingEnd ℂ) b = 1 := by
    calc
      _ = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by ring
      _ = 1 := h
  have h₂ : (starRingEnd ℂ) b * b + a * (starRingEnd ℂ) a = 1 := by
    calc
      _ = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by ring
      _ = 1 := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryOfRow, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, h₁, h₂] <;> ring

private theorem unitaryOfRow_mul_adjoint (a b : ℂ)
    (h : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1) :
    unitaryOfRow a b * (unitaryOfRow a b)ᴴ = 1 := by
  have h₃ : (starRingEnd ℂ) b * b + (starRingEnd ℂ) a * a = 1 := by
    calc
      _ = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by ring
      _ = 1 := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryOfRow, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, h, h₃] <;> ring

private theorem positiveBottAnchorRow_norm :
    positiveBottAnchorRow 0 0 * (starRingEnd ℂ) (positiveBottAnchorRow 0 0) +
      positiveBottAnchorRow 0 1 * (starRingEnd ℂ) (positiveBottAnchorRow 0 1) = 1 := by
  have h := congrArg
    (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
    positiveBottAnchorRow_mul_adjoint
  simpa [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply] using h

/-- A constant two-by-two unitary whose first row is the actual Bott anchor row. -/
def positiveBottAnchorUnitary : UnitaryMatrices 2 := by
  refine ⟨unitaryOfRow (positiveBottAnchorRow 0 0)
    (positiveBottAnchorRow 0 1), ?_⟩
  exact ⟨unitaryOfRow_adjoint_mul _ _ positiveBottAnchorRow_norm,
    unitaryOfRow_mul_adjoint _ _ positiveBottAnchorRow_norm⟩

/-- The standard first-coordinate line inside a two-dimensional trivial bundle. -/
def positiveBottFirstProjection : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

private theorem anchorUnitary_firstProjection_anchor :
    positiveBottAnchorUnitary.1ᴴ * positiveBottFirstProjection *
      positiveBottAnchorUnitary.1 =
        positiveBottAnchorRowᴴ * positiveBottAnchorRow := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveBottAnchorUnitary, unitaryOfRow,
      positiveBottFirstProjection, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]

/-- Constant unitary conjugation makes the Bott anchor line the first coordinate. -/
theorem positiveBottAnchorUnitary_conjugates :
    positiveBottAnchorUnitary.1 *
      bottProjection positiveBottAnchor.1 *
      positiveBottAnchorUnitary.1ᴴ = positiveBottFirstProjection := by
  have h := anchorUnitary_firstProjection_anchor
  rw [positiveBottAnchorRow_adjoint_mul] at h
  have hUU := positiveBottAnchorUnitary.2.2
  calc
    positiveBottAnchorUnitary.1 * bottProjection positiveBottAnchor.1 *
        positiveBottAnchorUnitary.1ᴴ =
      positiveBottAnchorUnitary.1 *
        (positiveBottAnchorUnitary.1ᴴ * positiveBottFirstProjection *
          positiveBottAnchorUnitary.1) *
        positiveBottAnchorUnitary.1ᴴ := by rw [h]
    _ = positiveBottFirstProjection := by
      calc
        _ = (positiveBottAnchorUnitary.1 * positiveBottAnchorUnitary.1ᴴ) *
            positiveBottFirstProjection *
            (positiveBottAnchorUnitary.1 * positiveBottAnchorUnitary.1ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = positiveBottFirstProjection := by rw [hUU]; simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

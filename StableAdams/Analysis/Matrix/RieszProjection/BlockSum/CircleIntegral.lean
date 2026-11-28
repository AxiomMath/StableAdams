module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Entrywise matrix circle integrals and diagonal block sums

Evaluation of a matrix entry is continuous and complex-linear, so it
commutes with a circle integral of an integrable matrix-valued function.
This gives the contour formula for canonical finite diagonal block sums.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

private def matrixEntryCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (i : ι) (j : κ) : Matrix ι κ ℂ →L[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

/-- Circle integration of a finite complex matrix is entrywise whenever
the matrix integrand is circle integrable. -/
theorem circleIntegral_matrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ℂ → Matrix ι κ ℂ) (hf : CircleIntegrable f 0 1)
    (i : ι) (j : κ) :
    (∮ z in C(0, 1), f z) i j = ∮ z in C(0, 1), f z i j := by
  have h := (matrixEntryCLM i j).intervalIntegral_comp_comm hf.out
  change (∫ θ : ℝ in 0..2 * Real.pi,
      (deriv (circleMap 0 1) θ • f (circleMap 0 1 θ)) i j) =
    (∫ θ : ℝ in 0..2 * Real.pi,
      deriv (circleMap 0 1) θ • f (circleMap 0 1 θ)) i j at h
  simpa only [circleIntegral, Matrix.smul_apply, smul_eq_mul] using h.symm

/-- The genuine matrix-valued circle integral of a canonical diagonal
block sum is the block sum of the two genuine contour integrals. -/
theorem circleIntegral_blockSum {m n : ℕ}
    (f : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hf : CircleIntegrable f 0 1) (hg : CircleIntegrable g 0 1)
    (hfg : CircleIntegrable (fun z => blockSum (f z) (g z)) 0 1) :
    (∮ z in C(0, 1), blockSum (f z) (g z)) =
      blockSum (∮ z in C(0, 1), f z) (∮ z in C(0, 1), g z) := by
  ext i j
  rw [circleIntegral_matrix_apply _ hfg]
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u with
  | inl u =>
      cases v with
      | inl v =>
          simpa [blockSum, Matrix.reindex_apply] using
            (circleIntegral_matrix_apply f hf u v).symm
      | inr v => simp [blockSum, Matrix.reindex_apply, circleIntegral]
  | inr u =>
      cases v with
      | inl v => simp [blockSum, Matrix.reindex_apply, circleIntegral]
      | inr v =>
          simpa [blockSum, Matrix.reindex_apply] using
            (circleIntegral_matrix_apply g hg u v).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

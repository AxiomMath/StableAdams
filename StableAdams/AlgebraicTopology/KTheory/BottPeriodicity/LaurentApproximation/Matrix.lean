module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.Scalar
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Finite Laurent approximation of matrix families

A continuous family of finite complex matrices on `X × Circle` admits a
uniform approximation by a matrix of finite Laurent sums with continuous
coefficients on `X`. If the original matrices are invertible, the
approximation can be chosen so the straight-line interpolation is invertible
at every parameter and circle point. The estimates use the finite-matrix
operator norm and therefore give a single uniform bound on the whole family.

This is a prerequisite for a parametric finite-clutching index. It does not
construct the index or a Bott inverse.
-/

open scoped Matrix.Norms.Operator

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The operator norm topology on finite matrices is definitionally the
-- product topology used by continuous matrix-valued maps.
local instance : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

private theorem matrix_norm_lt_of_entries_lt
    (A : Matrix ι ι ℂ) (ε : ℝ) (hε : 0 < ε)
    (hentry : ∀ i j, ‖A i j‖ < ε / ((Fintype.card ι : ℝ) + 1)) :
    ‖A‖ < ε := by
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ : 0 < ε / ((Fintype.card ι : ℝ) + 1) := div_pos hε hden
  have hmul : (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) < ε := by
    have heq : (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) =
        ε - ε / ((Fintype.card ι : ℝ) + 1) := by
      field_simp
      ring
    rw [heq]
    linarith
  change ‖fun i : ι => WithLp.toLp 1 (A i)‖ < ε
  rw [pi_norm_lt_iff hε]
  intro i
  rw [PiLp.norm_eq_of_L1]
  calc
    (∑ j : ι, ‖A i j‖) ≤ ∑ _j : ι, ε / ((Fintype.card ι : ℝ) + 1) := by
      exact Finset.sum_le_sum fun j _ => le_of_lt (hentry i j)
    _ = (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1)) := by simp
    _ < ε := hmul

/-- A single continuous complex scalar entry of a matrix family. -/
def matrixEntry (F : C(X × Circle, Matrix ι ι ℂ)) (i j : ι) : C(X × Circle, ℂ) :=
  ⟨fun p => F p i j, F.continuous.matrix_elem i j⟩

/-- A matrix of actual finite Laurent sums with parameter-dependent coefficients. -/
def finiteLaurentMatrix
    (c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ) : C(X × Circle, Matrix ι ι ℂ) :=
  ⟨fun p i j => finiteLaurentSum X (c i j) p,
    continuous_matrix fun i j => (finiteLaurentSum X (c i j)).continuous⟩

/-- Uniform matrix-valued Laurent approximation in the finite operator norm. -/
theorem exists_finite_laurent_matrix_approximation
    [T35Space X] [CompactSpace X]
    (F : C(X × Circle, Matrix ι ι ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ι → ι → (C(X, ℂ) × ℤ) →₀ ℂ,
      ‖finiteLaurentMatrix X c - F‖ < ε := by
  let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hchoice (i j : ι) :
      ∃ c : (C(X, ℂ) × ℤ) →₀ ℂ,
        ‖finiteLaurentSum X c - matrixEntry X F i j‖ < δ :=
    exists_finite_laurent_approximation X (matrixEntry X F i j) δ hδ
  choose c hc using hchoice
  refine ⟨c, (ContinuousMap.norm_lt_iff (finiteLaurentMatrix X c - F) hε).2 ?_⟩
  intro p
  apply matrix_norm_lt_of_entries_lt ((finiteLaurentMatrix X c - F) p) ε hε
  intro i j
  have hentry :=
    (ContinuousMap.norm_lt_iff (finiteLaurentSum X (c i j) - matrixEntry X F i j) hδ).1
      (hc i j) p
  change ‖(finiteLaurentSum X (c i j)) p - F p i j‖ < δ at hentry
  change ‖(finiteLaurentSum X (c i j)) p - F p i j‖ <
    ε / ((Fintype.card ι : ℝ) + 1)
  exact hentry

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

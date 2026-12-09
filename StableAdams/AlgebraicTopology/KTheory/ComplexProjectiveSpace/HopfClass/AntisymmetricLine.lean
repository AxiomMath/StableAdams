module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.ProjectionPath
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# On `ℂ²`: the end of the Hopf path is `P ⊗ P` plus the constant antisymmetric line

For a rank-one projection `P` of `ℂ²` (`P² = P`, `tr P = 1`):

* `det_zero_of_proj`: `P₀₀ P₁₁ = P₀₁ P₁₀` (and the same for `1 - P`);
* `kron_swap_of_det`: a `2 × 2` matrix with vanishing determinant has `(M ⊗ M) σ = M ⊗ M`;
* `antiM_idem`, `antiM_swap`, `swap_antiM`: the antisymmetrizer `A = (1 - σ)/2` is idempotent and absorbs `σ` as `-1`;
* **`two_axa`**: `2 A (P ⊗ (1-P)) A = A`, so **`qt_one_two`**: `Q₁ = P ⊗ P + A`, with `A` independent of `P`;
* `antiM_pp_of`: `A (M ⊗ M) = 0` for a `2 × 2` matrix `M` with vanishing determinant, in particular
  `A (P ⊗ P) = 0`.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

theorem antiM_idem {n : ℕ} : antiM n * antiM n = antiM n := by
  simp only [antiM, smul_mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, swapM_mul_swapM]
  module

theorem antiM_swap {n : ℕ} : antiM n * swapM n = -antiM n := by
  simp only [antiM, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, swapM_mul_swapM]
  module

theorem swap_antiM {n : ℕ} : swapM n * antiM n = -antiM n := by
  simp only [antiM, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, swapM_mul_swapM]
  module

theorem kron_swap_of_det (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M 0 0 * M 1 1 = M 0 1 * M 1 0) :
    (M ⊗ₖ M) * swapM 2 = M ⊗ₖ M := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [mul_swapM_apply]
  simp only [kroneckerMap_apply, Prod.swap]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;>
    first | ring1 | exact h | exact h.symm | (rw [mul_comm]; exact h) | (rw [mul_comm]; exact h.symm) |
      (rw [mul_comm, eq_comm, mul_comm]; exact h) | (rw [mul_comm, eq_comm, mul_comm]; exact h.symm) |
      (rw [mul_comm (M 1 1), mul_comm (M 1 0)]; exact h) | (rw [mul_comm (M 1 1), mul_comm (M 1 0)]; exact h.symm)

variable {P : Matrix (Fin 2) (Fin 2) ℂ}

theorem det_zero_of_proj (hP : P * P = P) (ht : trace P = 1) : P 0 0 * P 1 1 = P 0 1 * P 1 0 := by
  have h00 := congrFun (congrFun hP 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have ht' : P 0 0 + P 1 1 = 1 := by rw [trace, Fin.sum_univ_two] at ht; exact ht
  linear_combination (-1 : ℂ) * h00 + P 0 0 * ht'

theorem cpl_idem (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP]; abel

theorem cpl_trace (ht : trace P = 1) : trace (1 - P) = 1 := by
  rw [trace_sub, trace_one, ht]; simp; norm_num

theorem antiM_pp_of (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M 0 0 * M 1 1 = M 0 1 * M 1 0) :
    antiM 2 * (M ⊗ₖ M) = 0 := by
  rw [antiM, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, swapM_mul_kron, kron_swap_of_det M h, sub_self,
    smul_zero]

/-- **`2 A (P ⊗ (1 - P)) A = A`.** -/
theorem two_axa (hP : P * P = P) (ht : trace P = 1) : (2 : ℂ) • (antiM 2 * XP P * antiM 2) = antiM 2 := by
  have hd := det_zero_of_proj hP ht
  have hd' := det_zero_of_proj (cpl_idem hP) (cpl_trace ht)
  -- `A (σ X σ) A = A X A`
  have hsw : antiM 2 * (swapM 2 * XP P * swapM 2) * antiM 2 = antiM 2 * XP P * antiM 2 := by
    calc antiM 2 * (swapM 2 * XP P * swapM 2) * antiM 2
        = (antiM 2 * swapM 2) * XP P * (swapM 2 * antiM 2) := by simp only [Matrix.mul_assoc]
      _ = antiM 2 * XP P * antiM 2 := by rw [antiM_swap, swap_antiM, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.neg_mul, neg_neg]
  have hsx : swapM 2 * XP P * swapM 2 = (1 - P) ⊗ₖ P := by
    rw [swapM_mul_kron, Matrix.mul_assoc, swapM_mul_swapM, Matrix.mul_one]
  have hsum : XP P + (1 - P) ⊗ₖ P = 1 - P ⊗ₖ P - (1 - P) ⊗ₖ (1 - P) := by
    have e1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = (P + (1 - P)) ⊗ₖ (P + (1 - P)) := by
      rw [add_sub_cancel, one_kronecker_one]
    rw [e1, add_kronecker, kronecker_add, kronecker_add]
    abel
  have h2 : (2 : ℂ) • (antiM 2 * XP P * antiM 2) = antiM 2 * (XP P + (1 - P) ⊗ₖ P) * antiM 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, ← hsx, hsw, two_smul]
  rw [h2, hsum, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, antiM_idem,
    antiM_pp_of P hd, antiM_pp_of (1 - P) hd', Matrix.zero_mul, sub_zero, sub_zero]

/-- **The end of the Hopf path on `ℂ²`.** -/
theorem qt_one_two (hP : P * P = P) (ht : trace P = 1) : Qt P 1 = P ⊗ₖ P + antiM 2 := by
  rw [qt_one, two_axa hP ht]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

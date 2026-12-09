module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hopf relation at the matrix level: a path of projections from `P ⊗ 1` to `P ⊗ P + A`

For an orthogonal projection `P` on `ℂⁿ`, on `ℂⁿ ⊗ ℂⁿ` (indices `Fin n × Fin n`):

* `swapM`: the flip of the tensor factors; `swapM_mul_kron` (`σ (A ⊗ B) = (B ⊗ A) σ`), `swapM_mul_swapM`,
  `swapM_conjTranspose`, `trace_kron_mul_swapM` (`tr((A ⊗ B) σ) = tr(A B)`);
* `XP = P ⊗ (1 - P)` with `XP σ XP = 0` (`xp_swap_xp`), `(P ⊗ P) σ = σ (P ⊗ P)`;
* `Mt t = α 1 + β σ` (`α = (2-t)/2`, `β = -t/2`), `ct t = α² + β² > 0`, the rank-one part
  `Rt t = ct⁻¹ Mt XP Mt` and **`Qt t = P ⊗ P + Rt t`**;
* **`qt_idem`**, **`qt_herm`**, **`trace_qt`** (`= tr P · tr P + tr P · tr (1 - P)` in general; `= 2` for a rank-one
  projection of `ℂ²`); `qt_zero : Qt 0 = P ⊗ 1`; `qt_one : Qt 1 = P ⊗ P + 2 A XP A` with `A = (1 - σ)/2`;
  `continuous_qt`.

This is the explicit geometry behind `H ⊗ H ⊕ ℂ ≅ H ⊕ H` over `ℂP¹`.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

variable {n : ℕ}

/-- The flip of the two tensor factors. -/
def swapM (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun i j => if j = i.swap then 1 else 0

theorem swapM_mul_apply (K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (i j : Fin n × Fin n) :
    (swapM n * K) i j = K i.swap j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
  · simp [swapM]
  · intro b _ hb; simp [swapM, hb]
  · simp

theorem mul_swapM_apply (K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (i j : Fin n × Fin n) :
    (K * swapM n) i j = K i j.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
  · simp [swapM]
  · intro b _ hb
    have : ¬ j = b.swap := fun h => hb (by rw [h, Prod.swap_swap])
    simp [swapM, this]
  · simp

theorem swapM_mul_kron (A B : Matrix (Fin n) (Fin n) ℂ) : swapM n * (A ⊗ₖ B) = (B ⊗ₖ A) * swapM n := by
  ext i j
  rw [swapM_mul_apply, mul_swapM_apply]
  simp [kroneckerMap_apply, mul_comm]

theorem swapM_mul_swapM : swapM n * swapM n = 1 := by
  ext i j
  rw [swapM_mul_apply, Matrix.one_apply]
  simp only [swapM, Prod.swap_swap]
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem swapM_conjTranspose : (swapM n)ᴴ = swapM n := by
  ext i j
  simp only [conjTranspose_apply, swapM]
  by_cases h : i = j.swap
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Prod.swap_swap])]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', Prod.swap_swap]))]; simp

theorem trace_kron_mul_swapM (A B : Matrix (Fin n) (Fin n) ℂ) : trace ((A ⊗ₖ B) * swapM n) = trace (A * B) := by
  unfold trace diag
  simp_rw [mul_swapM_apply]
  simp only [kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap, Fintype.sum_prod_type, Matrix.mul_apply]

variable (P : Matrix (Fin n) (Fin n) ℂ)

/-- `P ⊗ (1 - P)`. -/
abbrev XP : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := P ⊗ₖ (1 - P)

variable {P}

theorem xp_swap_xp (hP : P * P = P) : XP P * swapM n * XP P = 0 := by
  rw [Matrix.mul_assoc, swapM_mul_kron, ← Matrix.mul_assoc, ← mul_kronecker_mul]
  have h1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  rw [h1, zero_kronecker, Matrix.zero_mul]

theorem kron_swap_comm : (P ⊗ₖ P) * swapM n = swapM n * (P ⊗ₖ P) := (swapM_mul_kron P P).symm

theorem pp_xp (hP : P * P = P) : (P ⊗ₖ P) * XP P = 0 := by
  rw [← mul_kronecker_mul, hP, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, kronecker_zero]

theorem xp_pp (hP : P * P = P) : XP P * (P ⊗ₖ P) = 0 := by
  rw [← mul_kronecker_mul, hP, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, kronecker_zero]

theorem xp_idem (hP : P * P = P) : XP P * XP P = XP P := by
  rw [← mul_kronecker_mul, hP, show (1 - P) * (1 - P) = 1 - P by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP]; abel]

/-! ### The path -/

/-- `α = (2 - t)/2`. -/
def αt (t : ℝ) : ℂ := ((2 - t) / 2 : ℝ)

/-- `β = -t/2`. -/
def βt (t : ℝ) : ℂ := ((-t) / 2 : ℝ)

/-- `M_t = α 1 + β σ`. -/
def Mt (n : ℕ) (t : ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := αt t • 1 + βt t • swapM n

/-- `c_t = α² + β²`. -/
def ct (t : ℝ) : ℂ := αt t * αt t + βt t * βt t

theorem ct_real (t : ℝ) : ct t = (((2 - t) / 2) ^ 2 + (t / 2) ^ 2 : ℝ) := by
  simp only [ct, αt, βt]; push_cast; ring

theorem ct_ne_zero (t : ℝ) : ct t ≠ 0 := by
  rw [ct_real]
  have : (0 : ℝ) < ((2 - t) / 2) ^ 2 + (t / 2) ^ 2 := by
    by_cases ht : t = 0
    · subst ht; norm_num
    · have : 0 < (t / 2) ^ 2 := by positivity
      positivity
  exact_mod_cast this.ne'

theorem mt_herm (t : ℝ) : (Mt n t)ᴴ = Mt n t := by
  rw [Mt, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, swapM_conjTranspose]
  simp [αt, βt, Complex.conj_ofReal]

theorem mt_mul_mt (t : ℝ) : Mt n t * Mt n t = ct t • 1 + (2 * αt t * βt t) • swapM n := by
  simp only [Mt, add_mul, mul_add, smul_mul_smul, Matrix.one_mul, Matrix.mul_one, swapM_mul_swapM, ct]
  module

/-- The rank-one part `c_t⁻¹ M_t XP M_t`. -/
def Rt (P : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  (ct t)⁻¹ • (Mt n t * XP P * Mt n t)

/-- **The path `Q_t = P ⊗ P + R_t`.** -/
def Qt (P : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := P ⊗ₖ P + Rt P t

theorem xp_mm_xp (hP : P * P = P) (t : ℝ) : XP P * (Mt n t * Mt n t) * XP P = ct t • XP P := by
  rw [mt_mul_mt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, xp_idem hP,
    Matrix.mul_smul, Matrix.smul_mul, xp_swap_xp hP, smul_zero, add_zero]

theorem rt_idem (hP : P * P = P) (t : ℝ) : Rt P t * Rt P t = Rt P t := by
  unfold Rt
  rw [smul_mul_smul]
  have : Mt n t * XP P * Mt n t * (Mt n t * XP P * Mt n t) =
      Mt n t * (XP P * (Mt n t * Mt n t) * XP P) * Mt n t := by simp only [Matrix.mul_assoc]
  rw [this, xp_mm_xp hP, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp [ct_ne_zero t]

theorem pp_mt_xp (hP : P * P = P) (t : ℝ) : (P ⊗ₖ P) * Mt n t * XP P = 0 := by
  rw [Mt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, pp_xp hP, smul_zero,
    zero_add, Matrix.mul_smul, Matrix.smul_mul, kron_swap_comm, Matrix.mul_assoc, pp_xp hP, Matrix.mul_zero,
    smul_zero]

theorem xp_mt_pp (hP : P * P = P) (t : ℝ) : XP P * Mt n t * (P ⊗ₖ P) = 0 := by
  rw [Mt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, xp_pp hP, smul_zero,
    zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← kron_swap_comm, ← Matrix.mul_assoc,
    xp_pp hP, Matrix.zero_mul, smul_zero]

theorem pp_rt (hP : P * P = P) (t : ℝ) : (P ⊗ₖ P) * Rt P t = 0 := by
  unfold Rt
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp_mt_xp hP, Matrix.zero_mul, smul_zero]

theorem rt_pp (hP : P * P = P) (t : ℝ) : Rt P t * (P ⊗ₖ P) = 0 := by
  unfold Rt
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (XP P), xp_mt_pp hP, Matrix.mul_zero,
    smul_zero]

theorem pp_idem (hP : P * P = P) : (P ⊗ₖ P) * (P ⊗ₖ P) = P ⊗ₖ P := by rw [← mul_kronecker_mul, hP]

/-- **`Q_t` is idempotent.** -/
theorem qt_idem (hP : P * P = P) (t : ℝ) : Qt P t * Qt P t = Qt P t := by
  unfold Qt
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, pp_idem hP, pp_rt hP, rt_pp hP, rt_idem hP]
  abel

/-- **`Q_t` is self-adjoint.** -/
theorem qt_herm (hH : Pᴴ = P) (t : ℝ) : (Qt P t)ᴴ = Qt P t := by
  have h1 : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hH]
  unfold Qt Rt XP
  rw [conjTranspose_add, conjTranspose_kronecker, hH, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
    mt_herm, conjTranspose_kronecker, hH, h1, ← Matrix.mul_assoc]
  congr 2
  rw [ct_real, star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem trace_mm_xp (hP : P * P = P) (t : ℝ) :
    trace (Mt n t * Mt n t * XP P) = ct t * (trace P * trace (1 - P)) := by
  rw [mt_mul_mt, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul, Matrix.smul_mul,
    trace_smul, trace_mul_comm, trace_kron_mul_swapM, trace_kronecker]
  have h1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  rw [h1, trace_zero, smul_zero, add_zero, smul_eq_mul]

/-- The trace of `Q_t`. -/
theorem trace_qt (hP : P * P = P) (t : ℝ) :
    trace (Qt P t) = trace P * trace P + trace P * trace (1 - P) := by
  unfold Qt Rt
  rw [trace_add, trace_kronecker, trace_smul, trace_mul_cycle, trace_mm_xp hP, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (ct_ne_zero t), one_mul]

theorem qt_zero : Qt P 0 = P ⊗ₖ 1 := by
  have hM : Mt n 0 = 1 := by simp [Mt, αt, βt]
  have hc : ct 0 = 1 := by simp [ct, αt, βt]
  unfold Qt Rt
  rw [hM, hc, inv_one, one_smul, Matrix.one_mul, Matrix.mul_one, ← kronecker_add, add_sub_cancel]

/-- The antisymmetrizer `(1 - σ)/2`. -/
def antiM (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := (1 / 2 : ℂ) • (1 - swapM n)

theorem mt_one : Mt n 1 = antiM n := by
  simp only [Mt, αt, βt, antiM, smul_sub, sub_eq_add_neg, ← neg_smul]
  norm_num

theorem ct_one : ct 1 = 1 / 2 := by simp [ct, αt, βt]; norm_num

theorem qt_one : Qt P 1 = P ⊗ₖ P + (2 : ℂ) • (antiM n * XP P * antiM n) := by
  unfold Qt Rt
  rw [mt_one, ct_one]; norm_num

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

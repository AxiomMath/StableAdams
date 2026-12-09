module

public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Eulerian idempotents of a multiplicative polynomial family

Let `R` be a field of characteristic zero and `A` an `R`-algebra. If `F : ℕ → A` is multiplicative
(`F j * F l = F (j l)`, `F 1 = 1`) and polynomial of degree `< n` in Newton form,
`F j = Σ_{k < n} C(j, k) • a k`, then `F j = Σ_{w < n} j^w • Q w` for the explicit
`Q w = Σ_{k < n} (k!)⁻¹ [X^w] (X)_k • a k` (falling factorials), and the `Q w` (`w < n`) are
orthogonal idempotents summing to `1` with `F j * Q w = Q w * F j = j^w • Q w`.
-/

open Polynomial Finset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights

variable {R : Type*} [Field R] [CharZero R]

/-- A polynomial identity `Σ_{w<n} j^w • Y w = 0` for all `j : ℕ` in an `R`-vector space forces
`Y w = 0` for `w < n`. -/
theorem eq_zero_of_forall_sum_pow_smul {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (Y : ℕ → M) (h : ∀ j : ℕ, ∑ w ∈ range n, ((j : R) ^ w) • Y w = 0) : ∀ w < n, Y w = 0 := by
  intro w hw
  rw [← Module.forall_dual_apply_eq_zero_iff R (Y w)]
  intro φ
  set p : R[X] := ∑ v ∈ range n, C (φ (Y v)) * X ^ v with hpdef
  have hp : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j : R)) Nat.cast_injective
    intro j
    have := congrArg φ (h j)
    rw [map_sum, map_zero] at this
    simp only [Set.mem_ofPred_eq, IsRoot, hpdef, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X]
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have := congrArg (fun q : R[X] => q.coeff w) hp
  simp only [hpdef, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_range, hw, ite_true, coeff_zero] at this
  exact this

variable {A : Type*} [Ring A] [Algebra R A]

/-- The Eulerian components `Q w = Σ_{k<n} (k!)⁻¹ [X^w] (X)_k • a k`. -/
def eulerQ (n : ℕ) (a : ℕ → A) (w : ℕ) : A :=
  ∑ k ∈ range n, (((k.factorial : R)⁻¹ * (descPochhammer R k).coeff w) • a k)

lemma choose_smul_eq (j k : ℕ) (x : A) (n : ℕ) (hk : k < n) :
    (j.choose k) • x =
      ∑ w ∈ range n, ((j : R) ^ w) • (((k.factorial : R)⁻¹ * (descPochhammer R k).coeff w) • x) := by
  have hfac : (k.factorial : R) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hchoose : ((j.choose k : ℕ) : R) = (k.factorial : R)⁻¹ * (descPochhammer R k).eval (j : R) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have heval : (descPochhammer R k).eval (j : R) =
      ∑ w ∈ range n, (descPochhammer R k).coeff w * (j : R) ^ w := by
    rw [eval_eq_sum_range' (n := n)]
    rw [descPochhammer_natDegree]; exact hk
  rw [← Nat.cast_smul_eq_nsmul R, hchoose, heval, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]
  congr 1
  ring

variable (n : ℕ) (F a : ℕ → A) (hF : ∀ j, F j = ∑ k ∈ range n, (j.choose k) • a k)
include hF

/-- `F j = Σ_{w<n} j^w • Q w`. -/
theorem eq_sum_pow_smul_eulerQ (j : ℕ) :
    F j = ∑ w ∈ range n, ((j : R) ^ w) • eulerQ (R := R) n a w := by
  rw [hF j]
  simp_rw [eulerQ, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact choose_smul_eq j k (a k) n (mem_range.mp hk)

variable (hmul : ∀ j l, F j * F l = F (j * l)) (h1 : F 1 = 1)
include hmul

theorem eulerQ_mul_F (w : ℕ) (hw : w < n) (l : ℕ) :
    eulerQ (R := R) n a w * F l = ((l : R) ^ w) • eulerQ (R := R) n a w := by
  have key : ∀ j : ℕ, ∑ v ∈ range n, ((j : R) ^ v) •
      (eulerQ (R := R) n a v * F l - ((l : R) ^ v) • eulerQ (R := R) n a v) = 0 := by
    intro j
    have e := hmul j l
    rw [eq_sum_pow_smul_eulerQ (R := R) n F a hF j, eq_sum_pow_smul_eulerQ (R := R) n F a hF (j * l),
      Finset.sum_mul] at e
    simp only [smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc]
    rw [e]
    simp_rw [smul_smul, Nat.cast_mul, mul_pow]
    exact sub_self _
  have := eq_zero_of_forall_sum_pow_smul (R := R) n _ key w hw
  exact sub_eq_zero.mp this

/-- The `Q w` are orthogonal idempotents. -/
theorem eulerQ_mul_eulerQ (w v : ℕ) (hw : w < n) (hv : v < n) :
    eulerQ (R := R) n a w * eulerQ (R := R) n a v =
      if v = w then eulerQ (R := R) n a w else 0 := by
  have key : ∀ l : ℕ, ∑ u ∈ range n, ((l : R) ^ u) •
      (eulerQ (R := R) n a w * eulerQ (R := R) n a u -
        if u = w then eulerQ (R := R) n a w else 0) = 0 := by
    intro l
    have e := eulerQ_mul_F (R := R) n F a hF hmul w hw l
    rw [eq_sum_pow_smul_eulerQ (R := R) n F a hF l, Finset.mul_sum] at e
    simp only [smul_sub, Finset.sum_sub_distrib, ← mul_smul_comm]
    rw [e]
    simp_rw [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' (range n) w]
    simp only [mem_range, hw, ite_true, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_forall_sum_pow_smul (R := R) n _ key v hv)

omit hmul in
include h1 in
/-- The `Q w` sum to `1`. -/
theorem sum_eulerQ : ∑ w ∈ range n, eulerQ (R := R) n a w = 1 := by
  rw [← h1, eq_sum_pow_smul_eulerQ (R := R) n F a hF 1]
  simp

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights

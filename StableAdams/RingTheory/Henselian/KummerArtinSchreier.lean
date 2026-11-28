module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Roots in henselian local rings: Kummer and Artin–Schreier

* `HenselianLocalRing.exists_pow_sub_eq`: in characteristic `p`, every element of the maximal ideal
  is `x ^ p - x`.
* `HenselianLocalRing.exists_pow_eq_one_add`: in a henselian local domain containing a primitive
  `ℓ`-th root of unity `ζ` (`ℓ` prime), every `1 + (ζ - 1) ^ ℓ * m` with `m ∈ 𝔪` is an `ℓ`-th power.
  (No assumption on the residue characteristic: the substitution `x = 1 + (ζ - 1) y` makes the
  equation monic with a simple root, since `ℓ = (ζ - 1) ^ (ℓ - 1) ε` with `ε` a unit.)
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing Finset

universe u

variable {H : Type u} [CommRing H] [HenselianLocalRing H]

/-- **Artin–Schreier roots.** -/
theorem HenselianLocalRing.exists_pow_sub_eq (p : ℕ) [Fact p.Prime] [CharP H p] {m : H}
    (hm : m ∈ maximalIdeal H) : ∃ x : H, x ^ p - x = m := by
  let f : H[X] := X ^ p - X - C m
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hf : f.Monic := by
    simp only [f, sub_sub]
    refine monic_X_pow_sub ?_
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_X]; exact_mod_cast hp
    · exact (degree_C_le).trans_lt (by exact_mod_cast (zero_lt_one.trans hp))
  obtain ⟨x, hx, -⟩ := HenselianLocalRing.is_henselian f hf 0
    (by simpa [f, zero_pow (Fact.out : p.Prime).ne_zero] using (maximalIdeal H).neg_mem hm)
    (by
      simp only [f, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero,
        eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, CharP.cast_eq_zero, zero_mul,
        zero_sub, map_natCast]
      exact isUnit_one.neg)
  refine ⟨x, ?_⟩
  have := hx
  simp only [f, IsRoot, eval_sub, eval_pow, eval_X, eval_C] at this
  exact sub_eq_zero.1 this

variable [IsDomain H]

/-- `ℓ = (ζ - 1) ^ (ℓ - 1) * ε` with `ε` a unit. -/
theorem IsPrimitiveRoot.exists_unit_mul_sub_one_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : H}
    (hζ : IsPrimitiveRoot ζ ℓ) : ∃ ε : H, IsUnit ε ∧ (ℓ : H) = (ζ - 1) ^ (ℓ - 1) * ε := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, (Nat.succ_pred_eq_of_pos hℓ.pos).symm⟩
  have h := hζ.prod_pow_sub_one_eq_order
  refine ⟨(-1) ^ n * ∏ k ∈ range n, ∑ i ∈ range (k + 1), ζ ^ i, ?_, ?_⟩
  · refine (isUnit_neg_one.pow n).mul (IsUnit.prod_iff.2 ?_)
    -- each geometric sum is a unit
    intro k hk
    refine hζ.geom_sum_isUnit hℓ.two_le ?_
    simp only [mem_range] at hk
    exact (Nat.coprime_of_lt_prime (n := k + 1) (p := n + 1) (by omega) (by omega) hℓ).symm
  · push_cast
    rw [← h]
    have : ∀ k ∈ range n, ζ ^ (k + 1) - 1 = (∑ i ∈ range (k + 1), ζ ^ i) * (ζ - 1) :=
      fun k _ => (geom_sum_mul ζ (k + 1)).symm
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, card_range]
    ring

/-- **Kummer roots in a henselian local domain**: if `ζ` is a primitive `ℓ`-th root of unity
(`ℓ` prime) and `m ∈ 𝔪`, then `1 + (ζ - 1) ^ ℓ * m` is an `ℓ`-th power. -/
theorem HenselianLocalRing.exists_pow_eq_one_add {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : H}
    (hζ : IsPrimitiveRoot ζ ℓ) {m : H} (hm : m ∈ maximalIdeal H) :
    ∃ x : H, x ^ ℓ = 1 + (ζ - 1) ^ ℓ * m := by
  obtain ⟨ε, hε, hℓε⟩ := IsPrimitiveRoot.exists_unit_mul_sub_one_pow hℓ hζ
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, (Nat.succ_pred_eq_of_pos hℓ.pos).symm⟩
  have hn : 1 ≤ n := by have := hℓ.two_le; omega
  set π := ζ - 1 with hπdef
  rw [Nat.add_sub_cancel] at hℓε
  -- the coefficients
  let b : ℕ → H := fun i => (((n + 1).choose (i + 1) / (n + 1) : ℕ) : H) * π ^ i * ε
  let G : H[X] := X ^ (n + 1) + (∑ i ∈ range n, C (b i) * X ^ (i + 1) - C m)
  have hdeg : (∑ i ∈ range n, C (b i) * X ^ (i + 1) - C m).degree < (n + 1 : ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
      simp only [mem_range] at hi
      exact_mod_cast (by omega : i + 1 < n + 1)
    · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos n)
  have hG : G.Monic := monic_X_pow_add hdeg
  have hG0 : G.eval 0 = -m := by
    simp [G, eval_finsetSum]
  have hG0' : G.derivative.eval 0 = ε := by
    simp only [G, derivative_add, derivative_X_pow, derivative_sub, derivative_sum,
      derivative_C_mul_X_pow, derivative_C, eval_add, eval_sub, eval_finsetSum, eval_mul,
      eval_C, eval_pow, eval_X, sub_zero]
    rw [zero_pow (by omega : n + 1 - 1 ≠ 0), mul_zero, zero_add,
      Finset.sum_eq_single 0]
    · simp [b]
    · intro i _ hi
      simp [Nat.add_sub_cancel, zero_pow hi]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  obtain ⟨y, hy, -⟩ := HenselianLocalRing.is_henselian G hG 0
    (by rw [hG0]; exact (maximalIdeal H).neg_mem hm) (by rw [hG0']; exact hε)
  refine ⟨π * y + 1, ?_⟩
  have hGy : y ^ (n + 1) + ∑ i ∈ range n, b i * y ^ (i + 1) - m = 0 := by
    have := hy
    simp only [G, IsRoot, eval_add, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X] at this
    rw [← this]; ring
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  have hterm : ∀ i ∈ range n, (π * y) ^ (i + 1) * 1 ^ (n + 1 - (i + 1)) *
      ((n + 1).choose (i + 1) : H) = π ^ (n + 1) * (b i * y ^ (i + 1)) := by
    intro i hi
    simp only [mem_range] at hi
    obtain ⟨q, hq⟩ := hℓ.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
    have hb : b i = (q : H) * π ^ i * ε := by
      simp only [b, hq, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
    rw [hb, hq]
    have hℓε' : ((n : H) + 1) = π ^ n * ε := by exact_mod_cast hℓε
    push_cast
    rw [hℓε']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have e : ∑ i ∈ range n, b i * y ^ (i + 1) = m - y ^ (n + 1) := by
    linear_combination hGy
  rw [e]
  simp
  ring

end StableAdams.HenselianJoin

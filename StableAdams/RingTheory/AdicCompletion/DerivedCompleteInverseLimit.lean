module

public import StableAdams.RingTheory.AdicCompletion.DerivedComplete
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inverse limits of bounded `p`-groups are derived `p`-complete

* **`isDC_of_tower`**: an abelian group `M` mapping to a tower of groups `G_s` with
  `g ^ (p ^ (s + 1)) = 1` on `G_s`, such that `M → lim G_s` is bijective, is derived
  `p`-complete.
-/

universe u v

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.DC

variable {p : ℕ} {M : Type u} [AddCommGroup M]

/-- The partial sums `∑_{i < N} pⁱ • y (k + i)`. -/
def psum (p : ℕ) (y : ℕ → M) (k N : ℕ) : M := ∑ i ∈ Finset.range N, p ^ i • y (k + i)

lemma psum_tel (y : ℕ → M) (k N : ℕ) :
    psum p y k N - p • psum p y (k + 1) N = y k - p ^ N • y (k + N) := by
  induction N with
  | zero => simp [psum]
  | succ N ih =>
    simp only [psum] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add]
    set S := ∑ i ∈ Finset.range N, p ^ i • y (k + i)
    set T := ∑ i ∈ Finset.range N, p ^ i • y (k + 1 + i)
    have hb : p • p ^ N • y (k + 1 + N) = p ^ (N + 1) • y (k + (N + 1)) := by
      rw [smul_smul, ← pow_succ', show k + 1 + N = k + (N + 1) by ring]
    calc S + p ^ N • y (k + N) - (p • T + p • p ^ N • y (k + 1 + N))
        = (S - p • T) + p ^ N • y (k + N) - p ^ (N + 1) • y (k + (N + 1)) := by
          rw [hb]; abel
      _ = y k - p ^ (N + 1) • y (k + (N + 1)) := by rw [ih]; abel

variable {G : ℕ → Type v} [∀ s, Group (G s)] (t : ∀ s, G (s + 1) →* G s)
  (φ : ∀ s, Multiplicative M →* G s)

lemma map_nsmul_mult (s : ℕ) (n : ℕ) (m : M) :
    φ s (Multiplicative.ofAdd (n • m)) = (φ s (Multiplicative.ofAdd m)) ^ n := by
  rw [← map_pow, ← ofAdd_nsmul]

/-- **Limits of bounded `p`-groups are derived `p`-complete.** -/
theorem isDC_of_tower (hφ : ∀ s m, t s (φ (s + 1) m) = φ s m)
    (hinj : ∀ m : M, (∀ s, φ s (Multiplicative.ofAdd m) = 1) → m = 0)
    (hsurj : ∀ g : ∀ s, G s, (∀ s, t s (g (s + 1)) = g s) →
      ∃ m : M, ∀ s, φ s (Multiplicative.ofAdd m) = g s)
    (hexp : ∀ s (g : G s), g ^ (p ^ (s + 1)) = 1) : IsDC p M := by
  have hkill : ∀ s (m : M), φ s (Multiplicative.ofAdd (p ^ (s + 1) • m)) = 1 := fun s m => by
    rw [map_nsmul_mult, hexp]
  refine ⟨fun x hx k => hinj _ fun s => ?_, fun y => ?_⟩
  · have key : ∀ j, x k = p ^ j • x (k + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [ih, smul_pow_succ, ← add_assoc, hx]
    rw [key (s + 1), hkill]
  · have hc : ∀ k, ∃ m : M, ∀ s, φ s (Multiplicative.ofAdd m) =
        φ s (Multiplicative.ofAdd (psum p y k (s + 1))) := fun k => by
      refine hsurj _ fun s => ?_
      rw [hφ]
      have e : psum p y k (s + 1 + 1) = psum p y k (s + 1) + p ^ (s + 1) • y (k + (s + 1)) := by
        simp only [psum]
        rw [Finset.sum_range_succ]
      rw [e, ofAdd_add, map_mul, hkill, mul_one]
    choose x hx using hc
    refine ⟨x, fun k => ?_⟩
    have h0 : x k - p • x (k + 1) - y k = 0 := hinj _ fun s => by
      have e : x k - p • x (k + 1) - y k =
          (x k - psum p y k (s + 1)) - p • (x (k + 1) - psum p y (k + 1) (s + 1)) -
            p ^ (s + 1) • y (k + (s + 1)) := by
        have hy := sub_eq_iff_eq_add.1 (psum_tel (p := p) y k (s + 1)).symm
        rw [smul_sub, hy]
        abel
      have hz : ∀ k', φ s (Multiplicative.ofAdd (x k' - psum p y k' (s + 1))) = 1 := fun k' => by
        rw [ofAdd_sub, map_div, hx, div_self']
      rw [e, ofAdd_sub, ofAdd_sub, map_div, map_div, hz, map_nsmul_mult, hz, hkill]
      simp
    exact sub_eq_zero.1 h0

end StableAdams.ArithmeticFractureSquare.ModP.DC

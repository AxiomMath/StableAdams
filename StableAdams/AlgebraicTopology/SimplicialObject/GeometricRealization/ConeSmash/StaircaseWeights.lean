module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ThresholdLabel
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.Homeomorph
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Staircase weights for `m` coordinates in degree `m`

`extN w k` is `0` at `0`, `w (k-1)` for `1 ≤ k ≤ m`, `1` beyond; the weight of vertex `i` of `Δᵐ` is
`extN w (m+1-i) - extN w (m-i)`. For sorted `w` in `I` these are nonnegative barycentric
coordinates (`stWN`) whose tail above `m - ρ` is `w ρ` (`tail_stWN`). For `m = 0` the unique vertex
has weight one.
-/

noncomputable section

open Topology unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- The extended sorted values. -/
def extN {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  if hk : k = 0 then 0 else if h : k ≤ m then w ⟨k - 1, by omega⟩ else 1

/-- The staircase weight of vertex `i`. -/
def wtN {m : ℕ} (w : Fin m → ℝ) (i : Fin (m + 1)) : ℝ := extN w (m + 1 - i) - extN w (m - i)

theorem extN_mono {m : ℕ} {w : Fin m → ℝ} (hw : Monotone w) (h0 : ∀ k, 0 ≤ w k)
    (h1 : ∀ k, w k ≤ 1) (k : ℕ) : extN w k ≤ extN w (k + 1) := by
  unfold extN
  by_cases hk : k = 0
  · subst hk
    simp only [dite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false]
    split_ifs
    · exact h0 _
    · exact zero_le_one
  · rw [dite_eq_right hk, dite_eq_right (show ¬(k + 1 = 0) by omega)]
    split_ifs with ha hb hb
    · exact hw (Fin.mk_le_mk.2 (by omega))
    · exact h1 _
    · omega
    · exact le_rfl

theorem tail_wtN {m : ℕ} (w : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k ≤ (i : ℕ)), wtN w i = extN w (m + 1 - k) := by
  have h := sum_fin_telescope (m := m) (fun i => extN w (m + 1 - i)) k (by omega)
  have h2 : extN w (m + 1 - (m + 1)) = 0 := by simp [extN]
  rw [h2, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wtN]
  congr 2
  omega

theorem extN_of {m : ℕ} (w : Fin m → ℝ) {k : ℕ} (h1 : k ≠ 0) (h2 : k ≤ m) :
    extN w k = w ⟨k - 1, by omega⟩ := by
  simp [extN, h1, h2]

/-- Staircase barycentric coordinates in degree `m` from sorted values. -/
def stWN {m : ℕ} (w : Fin m → ℝ) (hw : Monotone w) (h0 : ∀ k, 0 ≤ w k) (h1 : ∀ k, w k ≤ 1) :
    Δ.{u} (SimplexCategory.mk m) :=
  (SimplexCategory.toTopSet (SimplexCategory.mk m)).symm ⟨fun i => wtN w i, fun i => by
      simp only [wtN, sub_nonneg]
      have h := extN_mono hw h0 h1 (m - i)
      have hi : (i : ℕ) ≤ m := by
        have h' := i.isLt; simp only [SimplexCategory.len_mk] at h'; omega
      have e : m + 1 - (i : ℕ) = m - (i : ℕ) + 1 := by omega
      rw [e]
      exact h, by
      have := tail_wtN w 0 (by omega)
      simp only [Nat.zero_le, Finset.filter_true_of_mem, Finset.mem_univ, implies_true,
        Nat.sub_zero] at this
      rw [this]
      simp [extN]⟩

theorem coord_stWN {m : ℕ} (w : Fin m → ℝ) (hw h0 h1) (i : Fin (m + 1)) :
    coord (stWN.{u} w hw h0 h1) i = wtN w i := rfl

/-- The threshold of rank `ρ`. -/
def thN {m : ℕ} (ρ : Fin m) : Fin (m + 1) := ⟨m - ρ, by omega⟩

theorem thN_ne_zero {m : ℕ} (ρ : Fin m) : thN ρ ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp only [thN, Fin.val_zero] at this
  have := ρ.2
  omega

theorem tail_stWN {m : ℕ} (w : Fin m → ℝ) (hw h0 h1) (ρ : Fin m) :
    tail (stWN.{u} w hw h0 h1) (thN ρ) = w ρ := by
  have hk : ((thN ρ : Fin (m + 1)) : ℕ) ≤ m := by simp [thN]
  have e1 : tail (stWN.{u} w hw h0 h1) (thN ρ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => ((thN ρ : Fin (m + 1)) : ℕ) ≤ (i : ℕ)),
        wtN w i := by
    unfold tail
    exact Finset.sum_congr (Finset.filter_congr fun i _ => Fin.le_def) fun i _ => rfl
  rw [e1, tail_wtN _ _ hk]
  have hρ := ρ.2
  rw [extN_of _ (by simp only [thN]; omega) (by simp only [thN]; omega)]
  congr 1
  exact Fin.ext (by simp only [thN]; omega)

end StableAdams.SimplicialSpaceRealization

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Counting functions `i ↦ #{k ∈ J | k ≤ i}` on `Fin (m+1)`

Used to build the degeneracy collapsing equal vertex label sets.
-/

namespace StableAdams.SimplicialSpaceRealization

/-- `cnt J i = #{k ∈ J | k ≤ i}`. -/
def cnt {m : ℕ} (J : Finset (Fin (m + 1))) (i : Fin (m + 1)) : ℕ := (J.filter (· ≤ i)).card

theorem cnt_mono {m : ℕ} (J : Finset (Fin (m + 1))) : Monotone (cnt J) := fun i i' h =>
  Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans h⟩

theorem cnt_le_card {m : ℕ} (J : Finset (Fin (m + 1))) (i : Fin (m + 1)) : cnt J i ≤ J.card :=
  Finset.card_filter_le _ _

theorem cnt_last {m : ℕ} (J : Finset (Fin (m + 1))) : cnt J (Fin.last m) = J.card := by
  rw [cnt, Finset.filter_true_of_mem fun k _ => Fin.le_last k]

theorem cnt_zero {m : ℕ} (J : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∉ J) : cnt J 0 = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hle
  exact h0 (le_antisymm hle (Fin.zero_le _) ▸ hk)

theorem cnt_lt_of_mem {m : ℕ} (J : Finset (Fin (m + 1))) {i k : Fin (m + 1)} (hk : k ∈ J)
    (h : i < k) : cnt J i < cnt J k := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h.le⟩
  · have := hsub (Finset.mem_filter.2 ⟨hk, le_rfl⟩)
    simp only [Finset.mem_filter] at this
    exact absurd this.2 (not_le.2 h)

/-- One step. -/
theorem cnt_succ {m : ℕ} (J : Finset (Fin (m + 1))) (i : Fin (m + 1)) (hi : (i : ℕ) < m) :
    cnt J ⟨i + 1, by omega⟩ = cnt J i + if (⟨i + 1, by omega⟩ : Fin (m + 1)) ∈ J then 1 else 0 := by
  have : J.filter (· ≤ (⟨i + 1, by omega⟩ : Fin (m + 1))) =
      J.filter (· ≤ i) ∪ (J.filter (· = (⟨i + 1, by omega⟩ : Fin (m + 1)))) := by
    ext k
    by_cases hk : k ∈ J <;> simp only [Finset.mem_filter, Finset.mem_union, Fin.le_def,
      Fin.ext_iff, hk, true_and, false_and, or_self] <;> omega
  rw [cnt, this, Finset.card_union_of_disjoint]
  · rw [cnt]
    congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨⟨i + 1, by omega⟩, Finset.ext fun k => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨h, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro k hk rfl; exact h hk
  · rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_filter, Fin.le_def, Fin.ext_iff] at hk hk'
    omega

/-- **Discrete intermediate values**: every `1 ≤ v ≤ #J` is attained by `cnt J` at an element of
`J` (for `0 ∉ J`). -/
theorem exists_mem_cnt_eq {m : ℕ} (J : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∉ J) {v : ℕ}
    (hv : 1 ≤ v) (hvJ : v ≤ J.card) : ∃ k ∈ J, cnt J k = v := by
  classical
  obtain ⟨i, hi, hmin⟩ : ∃ i, v ≤ cnt J i ∧ ∀ i', v ≤ cnt J i' → i ≤ i' := by
    let S := Finset.univ.filter fun i => v ≤ cnt J i
    have hS : S.Nonempty := ⟨Fin.last m, by simp [S, cnt_last, hvJ]⟩
    refine ⟨S.min' hS, ?_, fun i' h' => S.min'_le _ (by simp [S, h'])⟩
    have := S.min'_mem hS
    simpa [S] using this
  have hi0 : (i : ℕ) ≠ 0 := by
    intro h
    have : i = 0 := Fin.ext h
    rw [this, cnt_zero J h0] at hi; omega
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (i : ℕ) = p + 1 := Nat.exists_eq_succ_of_ne_zero hi0
  let i' : Fin (m + 1) := ⟨p, by omega⟩
  have hlt : cnt J i' < v := by
    by_contra h
    push Not at h
    have := hmin i' h
    rw [Fin.le_def] at this
    simp [i'] at this; omega
  have hstep := cnt_succ J i' (by simp [i']; omega)
  have hii : (⟨i' + 1, by simp [i']; omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp [i', hp])
  rw [hii] at hstep
  split_ifs at hstep with hmem
  · exact ⟨i, hmem, by omega⟩
  · omega

end StableAdams.SimplicialSpaceRealization

module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone

@[expose] public section

/-!
# Interval labels as thresholds

A monotone label `a : [s] → [1]` is determined by its threshold: `thrLab k` is `1` exactly on the
vertices `≥ k`; surjective labels are exactly `thrLab k` with `1 ≤ k`. `tail t k = ∑_{i ≥ k} tᵢ`.
-/

noncomputable section

open CategoryTheory Topology unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- The label which is `1` exactly on the vertices `≥ k`. -/
def thrLab {s : SimplexCategory} (k : Fin (s.len + 1)) : s ⟶ one :=
  SimplexCategory.mkHom ⟨fun i => if k ≤ i then 1 else 0, fun i i' h => by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans h) h2
    · exact Fin.zero_le _
    · exact le_rfl⟩

theorem thrLab_apply {s : SimplexCategory} (k i : Fin (s.len + 1)) :
    thrLab k i = if k ≤ i then 1 else 0 := rfl

theorem thrLab_eq_one {s : SimplexCategory} (k i : Fin (s.len + 1)) : thrLab k i = 1 ↔ k ≤ i := by
  rw [thrLab_apply]; split_ifs with h <;> simp [h]

theorem thrLab_surjective {s : SimplexCategory} {k : Fin (s.len + 1)} (hk : k ≠ 0) :
    Function.Surjective (thrLab k) := by
  intro y
  rcases fin2_cases y with rfl | rfl
  · exact ⟨0, by rw [thrLab_apply, ite_eq_right]; exact fun h => hk (le_antisymm h (Fin.zero_le _))⟩
  · exact ⟨k, by rw [thrLab_apply, ite_eq_left le_rfl]⟩

/-- The threshold of a label. -/
def thr {s : SimplexCategory} (a : s ⟶ one) : Fin (s.len + 1) :=
  if h : ∃ i, a i = 1 then (Finset.univ.filter fun i => a i = 1).min' (by
    obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩) else 0

theorem eq_one_iff_thr_le {s : SimplexCategory} (a : s ⟶ one) (ha : Function.Surjective a)
    (i : Fin (s.len + 1)) : a i = 1 ↔ thr a ≤ i := by
  have h : ∃ i, a i = 1 := ha 1
  have hne : (Finset.univ.filter fun i => a i = 1).Nonempty := by
    obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩
  rw [thr, dite_eq_left h]
  constructor
  · intro hi; exact Finset.min'_le _ _ (by simpa using hi)
  · intro hle
    have hm := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have := a.toOrderHom.monotone hle
    have h1 : (1 : Fin 2) ≤ a i := hm ▸ this
    rcases fin2_cases (a i) with h' | h'
    · rw [h'] at h1; exact absurd h1 (by decide)
    · exact h'

theorem eq_thrLab {s : SimplexCategory} (a : s ⟶ one) (ha : Function.Surjective a) :
    a = thrLab (thr a) := by
  ext i
  change ((a i : Fin 2) : ℕ) = ((thrLab (thr a) i : Fin 2) : ℕ)
  congr 1
  have h := eq_one_iff_thr_le a ha i
  rw [thrLab_apply]
  split_ifs with h'
  · exact h.2 h'
  · rcases fin2_cases (a i) with h'' | h''
    · exact h''
    · exact absurd (h.1 h'') h'

theorem thr_ne_zero {s : SimplexCategory} (a : s ⟶ one) (ha : Function.Surjective a) : thr a ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := ha 0
  have := (eq_one_iff_thr_le a ha i).2 (h0 ▸ Fin.zero_le i)
  rw [hi] at this; exact absurd this (by decide)

theorem thr_thrLab {s : SimplexCategory} {k : Fin (s.len + 1)} (hk : k ≠ 0) : thr (thrLab k) = k := by
  have hs := thrLab_surjective hk
  have h1 := (eq_one_iff_thr_le _ hs k).1 ((thrLab_eq_one k k).2 le_rfl)
  have h2 := (thrLab_eq_one k _).1 ((eq_one_iff_thr_le _ hs _).2 le_rfl)
  exact le_antisymm h1 h2

/-- The tail mass `∑_{i ≥ k} tᵢ`. -/
def tail {s : SimplexCategory} (t : Δ.{u} s) (k : Fin (s.len + 1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => k ≤ i), coord t i

theorem tau_thrLab {s : SimplexCategory} (k : Fin (s.len + 1)) (t : Δ.{u} s) :
    (tau (thrLab k) t : ℝ) = tail t k := by
  simp only [tau, massI, tail, thrLab_eq_one]

theorem tau_eq_tail {s : SimplexCategory} (a : s ⟶ one) (ha : Function.Surjective a) (t : Δ.{u} s) :
    (tau a t : ℝ) = tail t (thr a) := by
  conv_lhs => rw [eq_thrLab a ha]
  exact tau_thrLab _ t

theorem tail_zero {s : SimplexCategory} (t : Δ.{u} s) : tail t 0 = 1 := by
  simp only [tail, Fin.zero_le, Finset.filter_true]
  exact sum_coord t

theorem tail_sub_tail_succ {s : SimplexCategory} (t : Δ.{u} s) (k : Fin (s.len + 1))
    (hk : (k : ℕ) < s.len) :
    tail t k - tail t ⟨k + 1, by omega⟩ = coord t k := by
  have : Finset.univ.filter (fun i : Fin (s.len + 1) => k ≤ i) =
      insert k (Finset.univ.filter fun i : Fin (s.len + 1) => (⟨k + 1, by omega⟩ : Fin _) ≤ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def]
    omega
  rw [tail, tail, this, Finset.sum_insert (by simp [Fin.le_def])]
  ring

theorem tail_last {s : SimplexCategory} (t : Δ.{u} s) :
    tail t (Fin.last s.len) = coord t (Fin.last s.len) := by
  have : Finset.univ.filter (fun i : Fin (s.len + 1) => Fin.last s.len ≤ i) = {Fin.last s.len} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => le_antisymm (Fin.le_last _) h, fun h => h ▸ le_rfl⟩
  rw [tail, this, Finset.sum_singleton]

theorem tail_strictAnti {s : SimplexCategory} (t : Δ.{u} s) (hpos : ∀ i, 0 < coord t i)
    {k k' : Fin (s.len + 1)} (h : k < k') : tail t k' < tail t k := by
  refine Finset.sum_lt_sum_of_subset ?_ (i := k) (by simp) (by simp [Fin.not_le.2 h]) (hpos k)
    fun i _ _ => coord_nonneg t i
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h.le.trans hi

end StableAdams.SimplicialSpaceRealization

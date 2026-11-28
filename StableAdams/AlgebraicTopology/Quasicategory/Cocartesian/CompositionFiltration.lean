module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Vertex-set combinatorics of the composition filtration

In `[q + 3]` put `T = {3, …, q + 3}`, `F₁ = [q + 3] ∖ {1}` and `[012]`. The cells are
`{0,1} ∪ J`, `{0,1,2} ∪ J` and `{1,2} ∪ J` for `J ⊆ T`. This file checks, at the level of vertex sets,
that each cell meets the previously attached faces exactly in the prescribed horn, as required by
`proof-cocartesian-composition-base-insertion` and `proof-relative-cocartesian-composition-filtration`.
-/

namespace StableAdams.SectionedFibrationClassification

namespace CompFilt

open Finset

variable (q : ℕ)

/-- The vertex `0`. -/
def x0 : Fin (q + 4) := ⟨0, by omega⟩
/-- The vertex `1`. -/
def x1 : Fin (q + 4) := ⟨1, by omega⟩
/-- The vertex `2`. -/
def x2 : Fin (q + 4) := ⟨2, by omega⟩
/-- The vertex `3`. -/
def x3 : Fin (q + 4) := ⟨3, by omega⟩

/-- The tail `T = {3, …, q + 3}`. -/
def T : Finset (Fin (q + 4)) := univ.filter fun v => 3 ≤ v.val

/-- `F₁ = [q + 3] ∖ {1}`. -/
def F1 : Finset (Fin (q + 4)) := univ.erase (x1 q)

/-- The triangle `[012]`. -/
def A012 : Finset (Fin (q + 4)) := {x0 q, x1 q, x2 q}

/-- The cell `{0, 1} ∪ J`. -/
def c01 (J : Finset (Fin (q + 4))) : Finset (Fin (q + 4)) := insert (x0 q) (insert (x1 q) J)
/-- The cell `{0, 1, 2} ∪ J`. -/
def c012 (J : Finset (Fin (q + 4))) : Finset (Fin (q + 4)) := insert (x0 q) (insert (x1 q) (insert (x2 q) J))
/-- The cell `{1, 2} ∪ J`. -/
def c12 (J : Finset (Fin (q + 4))) : Finset (Fin (q + 4)) := insert (x1 q) (insert (x2 q) J)

/-- Nonempty subsets of the tail. -/
def J1 : Finset (Finset (Fin (q + 4))) := (T q).powerset.filter fun J => J.Nonempty
/-- Nonempty proper subsets of the tail. -/
def J2 : Finset (Finset (Fin (q + 4))) := (T q).powerset.filter fun J => J.Nonempty ∧ J ≠ T q

variable {q}

lemma mem_T {v : Fin (q + 4)} : v ∈ T q ↔ 3 ≤ v.val := by simp [T]
lemma mem_F1 {v : Fin (q + 4)} : v ∈ F1 q ↔ v.val ≠ 1 := by simp [F1, x1, Fin.ext_iff]
lemma mem_A012 {v : Fin (q + 4)} : v ∈ A012 q ↔ v.val ≤ 2 := by
  simp only [A012, x0, x1, x2, mem_insert, mem_singleton, Fin.ext_iff]; omega
lemma mem_c01 {J : Finset (Fin (q + 4))} {v : Fin (q + 4)} : v ∈ c01 q J ↔ v.val ≤ 1 ∨ v ∈ J := by
  simp only [c01, x0, x1, mem_insert, Fin.ext_iff]
  by_cases h : v ∈ J <;> simp only [h, or_true, or_false]
  constructor <;> intro <;> omega
lemma mem_c012 {J : Finset (Fin (q + 4))} {v : Fin (q + 4)} : v ∈ c012 q J ↔ v.val ≤ 2 ∨ v ∈ J := by
  simp only [c012, x0, x1, x2, mem_insert, Fin.ext_iff]
  by_cases h : v ∈ J <;> simp only [h, or_true, or_false]
  constructor <;> intro <;> omega
lemma mem_c12 {J : Finset (Fin (q + 4))} {v : Fin (q + 4)} :
    v ∈ c12 q J ↔ v.val = 1 ∨ v.val = 2 ∨ v ∈ J := by
  simp only [c12, x1, x2, mem_insert, Fin.ext_iff]
lemma mem_J1 {J : Finset (Fin (q + 4))} : J ∈ J1 q ↔ (∀ v ∈ J, 3 ≤ v.val) ∧ J.Nonempty := by
  simp only [J1, mem_filter, mem_powerset]
  exact and_congr_left' ⟨fun h v hv => mem_T.1 (h hv), fun h v hv => mem_T.2 (h v hv)⟩
lemma mem_J2 {J : Finset (Fin (q + 4))} :
    J ∈ J2 q ↔ (∀ v ∈ J, 3 ≤ v.val) ∧ J.Nonempty ∧ J ≠ T q := by
  simp only [J2, mem_filter, mem_powerset]
  exact and_congr_left' ⟨fun h v hv => mem_T.1 (h hv), fun h v hv => mem_T.2 (h v hv)⟩

lemma x3_mem_T : x3 q ∈ T q := mem_T.2 le_rfl
lemma T_nonempty : (T q).Nonempty := ⟨_, x3_mem_T⟩
lemma T_mem_J1 : T q ∈ J1 q := mem_J1.2 ⟨fun _ h => mem_T.1 h, T_nonempty⟩

/-- A proper subset `J'` of the same or smaller cardinality misses a vertex of `J`. -/
lemma exists_mem_notMem {J J' : Finset (Fin (q + 4))} (h : J'.card < J.card) : ∃ t ∈ J, t ∉ J' := by
  by_contra hc
  push_neg at hc
  exact absurd (card_le_card hc) (by omega)

lemma inter_card_lt {J J' : Finset (Fin (q + 4))} (hc : J'.card = J.card) (hne : J' ≠ J) :
    (J ∩ J').card < J.card := by
  refine card_lt_card ⟨inter_subset_left, fun hsub => hne ?_⟩
  exact (eq_of_subset_of_card_le (fun v hv => mem_of_mem_inter_right (hsub hv)) hc.le).symm

lemma erase_card_lt {J : Finset (Fin (q + 4))} {t : Fin (q + 4)} (ht : t ∈ J) : (J.erase t).card < J.card :=
  card_erase_lt_of_mem ht

/-! ### Base insertion: cells `{1,2} ∪ J`, then `{0,1,2} ∪ J` -/

/-- The initial faces of the base insertion: `F₁` and `[012]`. -/
def DB0 : Set (Finset (Fin (q + 4))) := {F1 q, A012 q}

lemma mem_DB0 {U : Finset (Fin (q + 4))} : U ∈ DB0 (q := q) ↔ U = F1 q ∨ U = A012 q := Iff.rfl

theorem B1_H1 {J : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) (W : Finset (Fin (q + 4))) (hWJ : W ⊆ c12 q J) :
    ((∃ U ∈ DB0 (q := q), W ⊆ U) ∨ ∃ J' ∈ J1 q, J'.card < J.card ∧ W ⊆ c12 q J') ↔
      ∃ v ∈ c12 q J, v ≠ x2 q ∧ v ∉ W := by
  obtain ⟨hJT, ⟨t₀, ht₀⟩⟩ := mem_J1.1 hJ
  constructor
  · rintro (⟨U, hU, hWU⟩ | ⟨J', hJ', hlt, hWJ'⟩)
    · rcases mem_DB0.1 hU with rfl | rfl
      · exact ⟨x1 q, mem_c12.2 (Or.inl rfl), by simp [x1, x2, Fin.ext_iff], fun h => mem_F1.1 (hWU h) rfl⟩
      · exact ⟨t₀, mem_c12.2 (Or.inr (Or.inr ht₀)), fun e => by have := hJT _ ht₀; rw [e] at this; simp [x2] at this,
          fun h => by have := mem_A012.1 (hWU h); have := hJT _ ht₀; omega⟩
    · obtain ⟨t, ht, ht'⟩ := exists_mem_notMem hlt
      have h3 := hJT t ht
      refine ⟨t, mem_c12.2 (Or.inr (Or.inr ht)), fun e => by rw [e] at h3; simp [x2] at h3, fun h => ?_⟩
      rcases mem_c12.1 (hWJ' h) with h | h | h
      · omega
      · omega
      · exact ht' h
  · rintro ⟨v, hv, hv2, hvW⟩
    have hv2' : v.val ≠ 2 := fun e => hv2 (Fin.ext e)
    rcases mem_c12.1 hv with h1 | h2 | hvJ
    · refine Or.inl ⟨F1 q, Or.inl rfl, fun w hw => mem_F1.2 fun hw1 => hvW ?_⟩
      rwa [show v = w from Fin.ext (h1.trans hw1.symm)]
    · exact absurd h2 hv2'
    · by_cases hne : (J.erase v).Nonempty
      · refine Or.inr ⟨J.erase v, mem_J1.2 ⟨fun u hu => hJT u (mem_of_mem_erase hu), hne⟩, erase_card_lt hvJ,
          fun w hw => ?_⟩
        rcases mem_c12.1 (hWJ hw) with h | h | h
        · exact mem_c12.2 (Or.inl h)
        · exact mem_c12.2 (Or.inr (Or.inl h))
        · exact mem_c12.2 (Or.inr (Or.inr (mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩)))
      · refine Or.inl ⟨A012 q, Or.inr rfl, fun w hw => mem_A012.2 ?_⟩
        rcases mem_c12.1 (hWJ hw) with h | h | h
        · omega
        · omega
        · exact absurd ⟨w, mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩⟩ hne

theorem B1_H2 {J J' : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) (hJ' : J' ∈ J1 q) (hc : J'.card = J.card)
    (hne : J' ≠ J) (W : Finset (Fin (q + 4))) (hW : W ⊆ c12 q J) (hW' : W ⊆ c12 q J') :
    (∃ U ∈ DB0 (q := q), W ⊆ U) ∨ ∃ J'' ∈ J1 q, J''.card < J.card ∧ W ⊆ c12 q J'' := by
  obtain ⟨hJT, -⟩ := mem_J1.1 hJ
  have hsub : W ⊆ c12 q (J ∩ J') := fun w hw => by
    rcases mem_c12.1 (hW hw) with h | h | h
    · exact mem_c12.2 (Or.inl h)
    · exact mem_c12.2 (Or.inr (Or.inl h))
    · rcases mem_c12.1 (hW' hw) with h' | h' | h'
      · exact mem_c12.2 (Or.inl h')
      · exact mem_c12.2 (Or.inr (Or.inl h'))
      · exact mem_c12.2 (Or.inr (Or.inr (mem_inter.2 ⟨h, h'⟩)))
  by_cases hI : (J ∩ J').Nonempty
  · exact Or.inr ⟨J ∩ J', mem_J1.2 ⟨fun u hu => hJT u (mem_of_mem_inter_left hu), hI⟩, inter_card_lt hc hne, hsub⟩
  · refine Or.inl ⟨A012 q, Or.inr rfl, fun w hw => mem_A012.2 ?_⟩
    rcases mem_c12.1 (hsub hw) with h | h | h
    · omega
    · omega
    · exact absurd ⟨w, h⟩ hI

/-- The faces after the first base-insertion stage. -/
def DB1 : Set (Finset (Fin (q + 4))) := DB0 ∪ c12 q '' (J1 q : Set (Finset (Fin (q + 4))))

theorem B2_H1 {J : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) (W : Finset (Fin (q + 4))) (hWJ : W ⊆ c012 q J) :
    ((∃ U ∈ DB1 (q := q), W ⊆ U) ∨ ∃ J' ∈ J1 q, J'.card < J.card ∧ W ⊆ c012 q J') ↔
      ∃ v ∈ c012 q J, v ≠ x2 q ∧ v ∉ W := by
  obtain ⟨hJT, ⟨t₀, ht₀⟩⟩ := mem_J1.1 hJ
  constructor
  · rintro (⟨U, hU | ⟨J', hJ', rfl⟩, hWU⟩ | ⟨J', hJ', hlt, hWJ'⟩)
    · rcases mem_DB0.1 hU with rfl | rfl
      · exact ⟨x1 q, mem_c012.2 (Or.inl (by simp [x1])), by simp [x1, x2, Fin.ext_iff],
          fun h => mem_F1.1 (hWU h) rfl⟩
      · exact ⟨t₀, mem_c012.2 (Or.inr ht₀), fun e => by have := hJT _ ht₀; rw [e] at this; simp [x2] at this,
          fun h => by have := mem_A012.1 (hWU h); have := hJT _ ht₀; omega⟩
    · obtain ⟨hJ'T, -⟩ := mem_J1.1 hJ'
      refine ⟨x0 q, mem_c012.2 (Or.inl (by simp [x0])), by simp [x0, x2, Fin.ext_iff], fun h => ?_⟩
      rcases mem_c12.1 (hWU h) with h | h | h
      · simp [x0] at h
      · simp [x0] at h
      · have := hJ'T _ h; simp [x0] at this
    · obtain ⟨t, ht, ht'⟩ := exists_mem_notMem hlt
      have h3 := hJT t ht
      refine ⟨t, mem_c012.2 (Or.inr ht), fun e => by rw [e] at h3; simp [x2] at h3, fun h => ?_⟩
      rcases mem_c012.1 (hWJ' h) with h | h
      · omega
      · exact ht' h
  · rintro ⟨v, hv, hv2, hvW⟩
    have hv2' : v.val ≠ 2 := fun e => hv2 (Fin.ext e)
    rcases mem_c012.1 hv with hle | hvJ
    · by_cases h0 : v.val = 0
      · refine Or.inl ⟨c12 q J, Or.inr ⟨J, hJ, rfl⟩, fun w hw => ?_⟩
        rcases mem_c012.1 (hWJ hw) with h | h
        · have : w.val ≠ 0 := fun e => hvW (by rwa [show v = w from Fin.ext (h0.trans e.symm)])
          exact mem_c12.2 (by omega)
        · exact mem_c12.2 (Or.inr (Or.inr h))
      · have h1 : v.val = 1 := by omega
        refine Or.inl ⟨F1 q, Or.inl (Or.inl rfl), fun w hw => mem_F1.2 fun hw1 => hvW ?_⟩
        rwa [show v = w from Fin.ext (h1.trans hw1.symm)]
    · by_cases hne : (J.erase v).Nonempty
      · refine Or.inr ⟨J.erase v, mem_J1.2 ⟨fun u hu => hJT u (mem_of_mem_erase hu), hne⟩, erase_card_lt hvJ,
          fun w hw => ?_⟩
        rcases mem_c012.1 (hWJ hw) with h | h
        · exact mem_c012.2 (Or.inl h)
        · exact mem_c012.2 (Or.inr (mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩))
      · refine Or.inl ⟨A012 q, Or.inl (Or.inr rfl), fun w hw => mem_A012.2 ?_⟩
        rcases mem_c012.1 (hWJ hw) with h | h
        · exact h
        · exact absurd ⟨w, mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩⟩ hne

theorem B2_H2 {J J' : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) (hJ' : J' ∈ J1 q) (hc : J'.card = J.card)
    (hne : J' ≠ J) (W : Finset (Fin (q + 4))) (hW : W ⊆ c012 q J) (hW' : W ⊆ c012 q J') :
    (∃ U ∈ DB1 (q := q), W ⊆ U) ∨ ∃ J'' ∈ J1 q, J''.card < J.card ∧ W ⊆ c012 q J'' := by
  obtain ⟨hJT, -⟩ := mem_J1.1 hJ
  have hsub : W ⊆ c012 q (J ∩ J') := fun w hw => by
    rcases mem_c012.1 (hW hw) with h | h
    · exact mem_c012.2 (Or.inl h)
    · rcases mem_c012.1 (hW' hw) with h' | h'
      · exact mem_c012.2 (Or.inl h')
      · exact mem_c012.2 (Or.inr (mem_inter.2 ⟨h, h'⟩))
  by_cases hI : (J ∩ J').Nonempty
  · exact Or.inr ⟨J ∩ J', mem_J1.2 ⟨fun u hu => hJT u (mem_of_mem_inter_left hu), hI⟩, inter_card_lt hc hne, hsub⟩
  · refine Or.inl ⟨A012 q, Or.inl (Or.inr rfl), fun w hw => mem_A012.2 ?_⟩
    rcases mem_c012.1 (hsub hw) with h | h
    · exact h
    · exact absurd ⟨w, h⟩ hI

/-- The full cell `{0,1,2} ∪ T` is the whole simplex. -/
lemma c012_T : c012 q (T q) = univ := by
  ext v
  simp only [mem_c012, mem_T, mem_univ, iff_true]
  omega

/-! ### The composition filtration -/

/-- The initial faces: the facets of `Λ^0[F₁]` (deleting a vertex `v ≥ 2`) and `[012]`. -/
def DC0 : Set (Finset (Fin (q + 4))) := {U | ∃ v : Fin (q + 4), 2 ≤ v.val ∧ U = (F1 q).erase v} ∪ {A012 q}

lemma mem_DC0 {U : Finset (Fin (q + 4))} :
    U ∈ DC0 (q := q) ↔ (∃ v : Fin (q + 4), 2 ≤ v.val ∧ U = (F1 q).erase v) ∨ U = A012 q := Iff.rfl

lemma mem_F1_erase {v w : Fin (q + 4)} : w ∈ (F1 q).erase v ↔ w ≠ v ∧ w.val ≠ 1 := by
  rw [mem_erase, mem_F1]

theorem C1_H1 {J : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) (W : Finset (Fin (q + 4))) (hWJ : W ⊆ c01 q J) :
    ((∃ U ∈ DC0 (q := q), W ⊆ U) ∨ ∃ J' ∈ J1 q, J'.card < J.card ∧ W ⊆ c01 q J') ↔
      ∃ v ∈ c01 q J, v ≠ x0 q ∧ v ∉ W := by
  obtain ⟨hJT, ⟨t₀, ht₀⟩⟩ := mem_J1.1 hJ
  constructor
  · rintro (⟨U, hU, hWU⟩ | ⟨J', hJ', hlt, hWJ'⟩)
    · rcases mem_DC0.1 hU with ⟨v, -, rfl⟩ | rfl
      · exact ⟨x1 q, mem_c01.2 (Or.inl (by simp [x1])), by simp [x0, x1, Fin.ext_iff],
          fun h => (mem_F1_erase.1 (hWU h)).2 rfl⟩
      · exact ⟨t₀, mem_c01.2 (Or.inr ht₀), fun e => by have := hJT _ ht₀; rw [e] at this; simp [x0] at this,
          fun h => by have := mem_A012.1 (hWU h); have := hJT _ ht₀; omega⟩
    · obtain ⟨t, ht, ht'⟩ := exists_mem_notMem hlt
      have h3 := hJT t ht
      refine ⟨t, mem_c01.2 (Or.inr ht), fun e => by rw [e] at h3; simp [x0] at h3, fun h => ?_⟩
      rcases mem_c01.1 (hWJ' h) with h | h
      · omega
      · exact ht' h
  · rintro ⟨v, hv, hv0, hvW⟩
    have hv0' : v.val ≠ 0 := fun e => hv0 (Fin.ext e)
    rcases mem_c01.1 hv with hle | hvJ
    · have h1 : v.val = 1 := by omega
      refine Or.inl ⟨(F1 q).erase (x2 q), Or.inl ⟨x2 q, le_rfl, rfl⟩, fun w hw => mem_F1_erase.2 ⟨?_, ?_⟩⟩
      · intro e
        rcases mem_c01.1 (hWJ hw) with h | h
        · rw [e] at h; simp [x2] at h
        · have := hJT _ h; rw [e] at this; simp [x2] at this
      · intro hw1; apply hvW; rwa [show v = w from Fin.ext (h1.trans hw1.symm)]
    · by_cases hne : (J.erase v).Nonempty
      · refine Or.inr ⟨J.erase v, mem_J1.2 ⟨fun u hu => hJT u (mem_of_mem_erase hu), hne⟩, erase_card_lt hvJ,
          fun w hw => ?_⟩
        rcases mem_c01.1 (hWJ hw) with h | h
        · exact mem_c01.2 (Or.inl h)
        · exact mem_c01.2 (Or.inr (mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩))
      · refine Or.inl ⟨A012 q, Or.inr rfl, fun w hw => mem_A012.2 ?_⟩
        rcases mem_c01.1 (hWJ hw) with h | h
        · omega
        · exact absurd ⟨w, mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩⟩ hne

theorem C1_H2 {J J' : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) (hJ' : J' ∈ J1 q) (hc : J'.card = J.card)
    (hne : J' ≠ J) (W : Finset (Fin (q + 4))) (hW : W ⊆ c01 q J) (hW' : W ⊆ c01 q J') :
    (∃ U ∈ DC0 (q := q), W ⊆ U) ∨ ∃ J'' ∈ J1 q, J''.card < J.card ∧ W ⊆ c01 q J'' := by
  obtain ⟨hJT, -⟩ := mem_J1.1 hJ
  have hsub : W ⊆ c01 q (J ∩ J') := fun w hw => by
    rcases mem_c01.1 (hW hw) with h | h
    · exact mem_c01.2 (Or.inl h)
    · rcases mem_c01.1 (hW' hw) with h' | h'
      · exact mem_c01.2 (Or.inl h')
      · exact mem_c01.2 (Or.inr (mem_inter.2 ⟨h, h'⟩))
  by_cases hI : (J ∩ J').Nonempty
  · exact Or.inr ⟨J ∩ J', mem_J1.2 ⟨fun u hu => hJT u (mem_of_mem_inter_left hu), hI⟩, inter_card_lt hc hne, hsub⟩
  · refine Or.inl ⟨A012 q, Or.inr rfl, fun w hw => mem_A012.2 ?_⟩
    rcases mem_c01.1 (hsub hw) with h | h
    · omega
    · exact absurd ⟨w, h⟩ hI

/-- Faces after the first composition stage. -/
def DC1 : Set (Finset (Fin (q + 4))) := DC0 ∪ c01 q '' (J1 q : Set (Finset (Fin (q + 4))))

lemma exists_T_notMem {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) (hJ : J ≠ T q) :
    ∃ t ∈ T q, t ∉ J := by
  by_contra hc
  push_neg at hc
  exact hJ (Finset.Subset.antisymm (fun v hv => mem_T.2 (hJT v hv)) hc)

theorem C2_H1 {J : Finset (Fin (q + 4))} (hJ : J ∈ J2 q) (W : Finset (Fin (q + 4))) (hWJ : W ⊆ c012 q J) :
    ((∃ U ∈ DC1 (q := q), W ⊆ U) ∨ ∃ J' ∈ J2 q, J'.card < J.card ∧ W ⊆ c012 q J') ↔
      ∃ v ∈ c012 q J, v ≠ x0 q ∧ v ∉ W := by
  obtain ⟨hJT, ⟨t₀, ht₀⟩, hJne⟩ := mem_J2.1 hJ
  constructor
  · rintro (⟨U, hU | ⟨J', hJ', rfl⟩, hWU⟩ | ⟨J', hJ', hlt, hWJ'⟩)
    · rcases mem_DC0.1 hU with ⟨v, -, rfl⟩ | rfl
      · exact ⟨x1 q, mem_c012.2 (Or.inl (by simp [x1])), by simp [x0, x1, Fin.ext_iff],
          fun h => (mem_F1_erase.1 (hWU h)).2 rfl⟩
      · exact ⟨t₀, mem_c012.2 (Or.inr ht₀), fun e => by have := hJT _ ht₀; rw [e] at this; simp [x0] at this,
          fun h => by have := mem_A012.1 (hWU h); have := hJT _ ht₀; omega⟩
    · obtain ⟨hJ'T, -⟩ := mem_J1.1 hJ'
      refine ⟨x2 q, mem_c012.2 (Or.inl (by simp [x2])), by simp [x0, x2, Fin.ext_iff], fun h => ?_⟩
      rcases mem_c01.1 (hWU h) with h | h
      · simp [x2] at h
      · have := hJ'T _ h; simp [x2] at this
    · obtain ⟨t, ht, ht'⟩ := exists_mem_notMem hlt
      have h3 := hJT t ht
      refine ⟨t, mem_c012.2 (Or.inr ht), fun e => by rw [e] at h3; simp [x0] at h3, fun h => ?_⟩
      rcases mem_c012.1 (hWJ' h) with h | h
      · omega
      · exact ht' h
  · rintro ⟨v, hv, hv0, hvW⟩
    have hv0' : v.val ≠ 0 := fun e => hv0 (Fin.ext e)
    rcases mem_c012.1 hv with hle | hvJ
    · by_cases h1 : v.val = 1
      · obtain ⟨t, htT, htJ⟩ := exists_T_notMem hJT hJne
        have ht3 := mem_T.1 htT
        refine Or.inl ⟨(F1 q).erase t, Or.inl (Or.inl ⟨t, by omega, rfl⟩), fun w hw => mem_F1_erase.2 ⟨?_, ?_⟩⟩
        · rintro rfl
          rcases mem_c012.1 (hWJ hw) with h | h
          · omega
          · exact htJ h
        · intro hw1; apply hvW; rwa [show v = w from Fin.ext (h1.trans hw1.symm)]
      · have h2 : v.val = 2 := by omega
        refine Or.inl ⟨c01 q J, Or.inr ⟨J, mem_J1.2 ⟨hJT, ⟨t₀, ht₀⟩⟩, rfl⟩, fun w hw => ?_⟩
        rcases mem_c012.1 (hWJ hw) with h | h
        · have : w.val ≠ 2 := fun e => hvW (by rwa [show v = w from Fin.ext (h2.trans e.symm)])
          exact mem_c01.2 (Or.inl (by omega))
        · exact mem_c01.2 (Or.inr h)
    · by_cases hne : (J.erase v).Nonempty
      · refine Or.inr ⟨J.erase v, mem_J2.2 ⟨fun u hu => hJT u (mem_of_mem_erase hu), hne, fun e => ?_⟩,
          erase_card_lt hvJ, fun w hw => ?_⟩
        · have : v ∈ J.erase v := e ▸ mem_T.2 (hJT v hvJ)
          simp at this
        · rcases mem_c012.1 (hWJ hw) with h | h
          · exact mem_c012.2 (Or.inl h)
          · exact mem_c012.2 (Or.inr (mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩))
      · refine Or.inl ⟨A012 q, Or.inl (Or.inr rfl), fun w hw => mem_A012.2 ?_⟩
        rcases mem_c012.1 (hWJ hw) with h | h
        · exact h
        · exact absurd ⟨w, mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩⟩ hne

theorem C2_H2 {J J' : Finset (Fin (q + 4))} (hJ : J ∈ J2 q) (hJ' : J' ∈ J2 q) (hc : J'.card = J.card)
    (hne : J' ≠ J) (W : Finset (Fin (q + 4))) (hW : W ⊆ c012 q J) (hW' : W ⊆ c012 q J') :
    (∃ U ∈ DC1 (q := q), W ⊆ U) ∨ ∃ J'' ∈ J2 q, J''.card < J.card ∧ W ⊆ c012 q J'' := by
  obtain ⟨hJT, -, hJne⟩ := mem_J2.1 hJ
  have hsub : W ⊆ c012 q (J ∩ J') := fun w hw => by
    rcases mem_c012.1 (hW hw) with h | h
    · exact mem_c012.2 (Or.inl h)
    · rcases mem_c012.1 (hW' hw) with h' | h'
      · exact mem_c012.2 (Or.inl h')
      · exact mem_c012.2 (Or.inr (mem_inter.2 ⟨h, h'⟩))
  by_cases hI : (J ∩ J').Nonempty
  · refine Or.inr ⟨J ∩ J', mem_J2.2 ⟨fun u hu => hJT u (mem_of_mem_inter_left hu), hI, fun e => ?_⟩,
      inter_card_lt hc hne, hsub⟩
    exact hJne (Finset.Subset.antisymm (fun v hv => mem_T.2 (hJT v hv))
      (fun v hv => mem_of_mem_inter_left (e ▸ hv : v ∈ J ∩ J')))
  · refine Or.inl ⟨A012 q, Or.inl (Or.inr rfl), fun w hw => mem_A012.2 ?_⟩
    rcases mem_c012.1 (hsub hw) with h | h
    · exact h
    · exact absurd ⟨w, h⟩ hI

/-- Faces after the second composition stage. -/
def DC2 : Set (Finset (Fin (q + 4))) := DC1 ∪ c012 q '' (J2 q : Set (Finset (Fin (q + 4))))

theorem C3_H1 (W : Finset (Fin (q + 4))) (hWJ : W ⊆ c12 q (T q)) :
    ((∃ U ∈ DC2 (q := q), W ⊆ U) ∨ ∃ J' ∈ ({T q} : Finset (Finset (Fin (q + 4)))),
        J'.card < (T q).card ∧ W ⊆ c12 q J') ↔
      ∃ v ∈ c12 q (T q), v ≠ x1 q ∧ v ∉ W := by
  constructor
  · rintro (⟨U, (hU | ⟨J', hJ', rfl⟩) | ⟨J', hJ', rfl⟩, hWU⟩ | ⟨J', hJ', hlt, -⟩)
    · rcases mem_DC0.1 hU with ⟨v, hv2, rfl⟩ | rfl
      · refine ⟨v, mem_c12.2 ?_, fun e => by rw [e] at hv2; simp [x1] at hv2, fun h => (mem_F1_erase.1 (hWU h)).1 rfl⟩
        by_cases h2 : v.val = 2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_T.2 (by omega)))
      · exact ⟨x3 q, mem_c12.2 (Or.inr (Or.inr x3_mem_T)), by simp [x1, x3, Fin.ext_iff],
          fun h => by have := mem_A012.1 (hWU h); simp [x3] at this⟩
    · obtain ⟨hJ'T, -⟩ := mem_J1.1 hJ'
      refine ⟨x2 q, mem_c12.2 (Or.inr (Or.inl rfl)), by simp [x1, x2, Fin.ext_iff], fun h => ?_⟩
      rcases mem_c01.1 (hWU h) with h | h
      · simp [x2] at h
      · have := hJ'T _ h; simp [x2] at this
    · obtain ⟨hJ'T, -, hJ'ne⟩ := mem_J2.1 hJ'
      obtain ⟨t, htT, htJ⟩ := exists_T_notMem hJ'T hJ'ne
      have ht3 := mem_T.1 htT
      refine ⟨t, mem_c12.2 (Or.inr (Or.inr htT)), fun e => by rw [e] at ht3; simp [x1] at ht3, fun h => ?_⟩
      rcases mem_c012.1 (hWU h) with h | h
      · omega
      · exact htJ h
    · rw [mem_singleton.1 hJ'] at hlt; exact absurd hlt (lt_irrefl _)
  · rintro ⟨v, hv, hv1, hvW⟩
    have hv1' : v.val ≠ 1 := fun e => hv1 (Fin.ext e)
    rcases mem_c12.1 hv with h1 | h2 | hvT
    · exact absurd h1 hv1'
    · refine Or.inl ⟨c01 q (T q), Or.inl (Or.inr ⟨T q, T_mem_J1, rfl⟩), fun w hw => ?_⟩
      rcases mem_c12.1 (hWJ hw) with h | h | h
      · exact mem_c01.2 (Or.inl (by omega))
      · exact absurd hw (by rwa [show w = v from Fin.ext (h.trans h2.symm)])
      · exact mem_c01.2 (Or.inr h)
    · by_cases hne : ((T q).erase v).Nonempty
      · refine Or.inl ⟨c012 q ((T q).erase v), Or.inr ⟨(T q).erase v,
          mem_J2.2 ⟨fun u hu => mem_T.1 (mem_of_mem_erase hu), hne, fun e => by
            have : v ∈ (T q).erase v := by rw [e]; exact hvT
            simp at this⟩, rfl⟩, fun w hw => ?_⟩
        rcases mem_c12.1 (hWJ hw) with h | h | h
        · exact mem_c012.2 (Or.inl (by omega))
        · exact mem_c012.2 (Or.inl (by omega))
        · exact mem_c012.2 (Or.inr (mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩))
      · refine Or.inl ⟨A012 q, Or.inl (Or.inl (Or.inr rfl)), fun w hw => mem_A012.2 ?_⟩
        rcases mem_c12.1 (hWJ hw) with h | h | h
        · omega
        · omega
        · exact absurd ⟨w, mem_erase.2 ⟨fun e => hvW (e ▸ hw), h⟩⟩ hne

/-- Faces after the third composition stage. -/
def DC3 : Set (Finset (Fin (q + 4))) := DC2 ∪ c12 q '' (({T q} : Finset (Finset (Fin (q + 4)))) : Set _)

/-- **The final domain contains `Λ^1[q + 3]`**: every face missing a vertex `j ≠ 1` lies in it. -/
theorem horn_le_DC3 (W : Finset (Fin (q + 4))) (j : Fin (q + 4)) (hj : j ≠ x1 q) (hW : W ⊆ univ.erase j) :
    ∃ U ∈ DC3 (q := q), W ⊆ U := by
  have hj' : j.val ≠ 1 := fun e => hj (Fin.ext e)
  have hWj : ∀ w ∈ W, w ≠ j := fun w hw => (mem_erase.1 (hW hw)).1
  by_cases h0 : j.val = 0
  · refine ⟨c12 q (T q), Or.inr ⟨T q, by simp, rfl⟩, fun w hw => mem_c12.2 ?_⟩
    have : w.val ≠ 0 := fun e => hWj w hw (Fin.ext (e.trans h0.symm))
    by_cases h1 : w.val = 1
    · exact Or.inl h1
    · by_cases h2 : w.val = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (mem_T.2 (by omega)))
  · by_cases h2 : j.val = 2
    · refine ⟨c01 q (T q), Or.inl (Or.inl (Or.inr ⟨T q, T_mem_J1, rfl⟩)), fun w hw => mem_c01.2 ?_⟩
      have : w.val ≠ 2 := fun e => hWj w hw (Fin.ext (e.trans h2.symm))
      by_cases h : w.val ≤ 1
      · exact Or.inl h
      · exact Or.inr (mem_T.2 (by omega))
    · have hjT : j ∈ T q := mem_T.2 (by omega)
      by_cases hne : ((T q).erase j).Nonempty
      · refine ⟨c012 q ((T q).erase j), Or.inl (Or.inr ⟨(T q).erase j,
          mem_J2.2 ⟨fun u hu => mem_T.1 (mem_of_mem_erase hu), hne, fun e => by
            have : j ∈ (T q).erase j := by rw [e]; exact hjT
            simp at this⟩, rfl⟩), fun w hw => mem_c012.2 ?_⟩
        by_cases h : w.val ≤ 2
        · exact Or.inl h
        · exact Or.inr (mem_erase.2 ⟨hWj w hw, mem_T.2 (by omega)⟩)
      · refine ⟨A012 q, Or.inl (Or.inl (Or.inl (Or.inr rfl))), fun w hw => mem_A012.2 ?_⟩
        by_contra h
        exact hne ⟨w, mem_erase.2 ⟨hWj w hw, mem_T.2 (by omega)⟩⟩

/-- **The initial faces lie in `Λ^1[q + 3]`.** -/
theorem DC0_le_horn {U : Finset (Fin (q + 4))} (hU : U ∈ DC0 (q := q)) :
    ∃ j ≠ x1 q, U ⊆ univ.erase j := by
  rcases mem_DC0.1 hU with ⟨v, hv2, rfl⟩ | rfl
  · exact ⟨v, fun e => by rw [e] at hv2; simp [x1] at hv2,
      fun w hw => mem_erase.2 ⟨(mem_F1_erase.1 hw).1, mem_univ _⟩⟩
  · exact ⟨x3 q, by simp [x1, x3, Fin.ext_iff], fun w hw => mem_erase.2 ⟨fun e => by
      have := mem_A012.1 hw; rw [e] at this; simp [x3] at this, mem_univ _⟩⟩

/-- The intersection of `Λ^0[F₁]` and `[012]` is the edge `[02]`. -/
theorem DC0_inter (W : Finset (Fin (q + 4))) (hWA : W ⊆ A012 q) :
    (∃ v : Fin (q + 4), 2 ≤ v.val ∧ W ⊆ (F1 q).erase v) ↔ W ⊆ {x0 q, x2 q} := by
  constructor
  · rintro ⟨v, -, hv⟩ w hw
    have h1 := (mem_F1_erase.1 (hv hw)).2
    have h2 := mem_A012.1 (hWA hw)
    simp only [mem_insert, mem_singleton, x0, x2, Fin.ext_iff]
    omega
  · intro h
    refine ⟨x3 q, by simp [x3], fun w hw => mem_F1_erase.2 ?_⟩
    have := h hw
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> simp [x0, x1, x2, x3, Fin.ext_iff]

end CompFilt

end StableAdams.SectionedFibrationClassification

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Counting epimorphisms of the simplex category

A monotone surjection `Fin (p + 1) → Fin (k + 1)` is determined by its set of jumps, a `k`-element
subset of `Fin p`; hence there are `p.choose k` epimorphisms `⦋p⦌ ⟶ ⦋k⦌`, and as many elements of
`Splitting.IndexSet (op ⦋p⦌)` of length `k`.
-/

open CategoryTheory Opposite Finset
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory.EpiCount

variable {p k : ℕ}

/-- The jumps of a map `Fin (p + 1) → Fin (k + 1)`. -/
def jumps (f : Fin (p + 1) → Fin (k + 1)) : Finset (Fin p) :=
  univ.filter fun i => f i.castSucc ≠ f i.succ

/-- The number of elements of `S` below `j`. -/
def stair (S : Finset (Fin p)) (j : Fin (p + 1)) : ℕ := (S.filter fun i => i.val < j.val).card

lemma stair_zero (S : Finset (Fin p)) : stair S 0 = 0 := by
  simp [stair]

lemma stair_succ (S : Finset (Fin p)) (i : Fin p) :
    stair S i.succ = stair S i.castSucc + if i ∈ S then 1 else 0 := by
  unfold stair
  have : S.filter (fun j : Fin p => j.val < i.succ.val) =
      S.filter (fun j : Fin p => j.val < i.castSucc.val) ∪ S.filter (fun j => j = i) := by
    ext j
    simp only [Fin.val_succ, Fin.val_castSucc, mem_union, mem_filter]
    constructor
    · rintro ⟨hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, Fin.ext h⟩
    · rintro (⟨hj, h⟩ | ⟨hj, rfl⟩)
      · exact ⟨hj, Nat.lt_succ_of_lt h⟩
      · exact ⟨hj, Nat.lt_succ_self _⟩
  rw [this, card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨i, ?_⟩
      ext j
      simp only [mem_filter, mem_singleton]
      exact ⟨fun hj => hj.2, fun hj => ⟨hj ▸ h, hj⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; rintro j hj rfl; exact h hj
  · rw [disjoint_filter]; rintro j _ h rfl; simp at h

lemma stair_le (S : Finset (Fin p)) (j : Fin (p + 1)) : stair S j ≤ S.card :=
  card_filter_le _ _

lemma stair_last (S : Finset (Fin p)) : stair S (Fin.last p) = S.card := by
  unfold stair
  congr 1
  exact filter_true_of_mem fun i _ => i.isLt

lemma stair_mono (S : Finset (Fin p)) : Monotone (stair S) := fun a b h =>
  card_le_card (monotone_filter_right _ fun i _ hi => lt_of_lt_of_le hi (Fin.le_iff_val_le_val.1 h))

/-- The monotone map with jump set `S`. -/
def ofJumps (S : Finset (Fin p)) (hS : S.card = k) : Fin (p + 1) →o Fin (k + 1) where
  toFun j := ⟨stair S j, Nat.lt_succ_of_le (hS ▸ stair_le S j)⟩
  monotone' _ _ h := Fin.mk_le_mk.2 (stair_mono S h)

lemma exists_stair_eq (S : Finset (Fin p)) :
    ∀ j : Fin (p + 1), ∀ v ≤ stair S j, ∃ j', stair S j' = v := by
  refine Fin.induction ?_ fun i ih v hv => ?_
  · intro v hv
    exact ⟨0, by rw [stair_zero] at hv ⊢; omega⟩
  · rw [stair_succ] at hv
    by_cases h : v ≤ stair S i.castSucc
    · exact ih v h
    · refine ⟨i.succ, ?_⟩
      rw [stair_succ]
      split_ifs at hv ⊢ <;> omega

lemma ofJumps_surjective (S : Finset (Fin p)) (hS : S.card = k) :
    Function.Surjective (ofJumps S hS) := by
  intro v
  obtain ⟨j, hj⟩ := exists_stair_eq S (Fin.last p) v (by rw [stair_last, hS]; exact Fin.is_le v)
  exact ⟨j, Fin.ext hj⟩

lemma jumps_ofJumps (S : Finset (Fin p)) (hS : S.card = k) : jumps (ofJumps S hS) = S := by
  ext i
  have h := stair_succ S i
  simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and]
  change (⟨stair S i.castSucc, _⟩ : Fin (k + 1)) ≠ ⟨stair S i.succ, _⟩ ↔ i ∈ S
  rw [Ne, Fin.mk.injEq, h]
  split_ifs with hi <;> simp [hi]

section Surjection

variable (f : Fin (p + 1) →o Fin (k + 1)) (hf : Function.Surjective f)
include hf

lemma map_zero_of_surjective : f 0 = 0 := by
  obtain ⟨j, hj⟩ := hf 0
  exact le_antisymm (hj ▸ f.monotone (Fin.zero_le j)) (Fin.zero_le _)

lemma map_succ_le (i : Fin p) : (f i.succ).val ≤ (f i.castSucc).val + 1 := by
  by_contra hlt
  push_neg at hlt
  have hv : (f i.castSucc).val + 1 < k + 1 := lt_trans hlt (f i.succ).isLt
  obtain ⟨j, hj⟩ := hf ⟨_, hv⟩
  rcases le_or_gt j i.castSucc with h | h
  · have := f.monotone h
    rw [hj] at this
    exact absurd (Fin.le_iff_val_le_val.1 this) (by simp)
  · have h' : i.succ ≤ j := Fin.castSucc_lt_iff_succ_le.1 h
    have := f.monotone h'
    rw [hj] at this
    exact absurd (Fin.le_iff_val_le_val.1 this) (by simp; omega)

lemma map_eq_stair : ∀ j, (f j).val = stair (jumps f) j := by
  refine Fin.induction ?_ fun i ih => ?_
  · rw [map_zero_of_surjective f hf, stair_zero]; rfl
  · rw [stair_succ, ← ih]
    have hle : f i.castSucc ≤ f i.succ := f.monotone (Fin.castSucc_le_succ i)
    have := map_succ_le f hf i
    have hmem : i ∈ jumps f ↔ f i.castSucc ≠ f i.succ := by simp [jumps]
    split_ifs with h
    · have hne := hmem.1 h
      have : (f i.castSucc).val ≠ (f i.succ).val := fun e => hne (Fin.ext e)
      have := Fin.le_iff_val_le_val.1 hle
      omega
    · have : f i.castSucc = f i.succ := by by_contra hc; exact h (hmem.2 hc)
      rw [this]; rfl

lemma card_jumps : (jumps f).card = k := by
  have h1 := map_eq_stair f hf (Fin.last p)
  rw [stair_last] at h1
  obtain ⟨j, hj⟩ := hf (Fin.last k)
  have : f (Fin.last p) = Fin.last k :=
    le_antisymm (Fin.le_last _) (hj ▸ f.monotone (Fin.le_last j))
  rw [this, Fin.val_last] at h1
  exact h1.symm

lemma ofJumps_jumps : ofJumps (jumps f) (card_jumps f hf) = f := by
  ext j
  exact (map_eq_stair f hf j).symm

end Surjection

/-- Monotone surjections are equivalent to their jump sets. -/
def surjEquiv : {f : Fin (p + 1) →o Fin (k + 1) // Function.Surjective f} ≃
    {S : Finset (Fin p) // S.card = k} where
  toFun f := ⟨jumps f.1, card_jumps f.1 f.2⟩
  invFun S := ⟨ofJumps S.1 S.2, ofJumps_surjective S.1 S.2⟩
  left_inv f := Subtype.ext (ofJumps_jumps f.1 f.2)
  right_inv S := Subtype.ext (jumps_ofJumps S.1 S.2)

instance : Fintype {f : Fin (p + 1) →o Fin (k + 1) // Function.Surjective f} :=
  Fintype.ofEquiv _ surjEquiv.symm

theorem card_surj : Fintype.card {f : Fin (p + 1) →o Fin (k + 1) // Function.Surjective f} =
    p.choose k := by
  rw [Fintype.card_congr surjEquiv, Fintype.card_finset_len, Fintype.card_fin]

/-- The morphism `⦋p⦌ ⟶ ⦋k⦌` of a monotone map. -/
def homOf (f : Fin (p + 1) →o Fin (k + 1)) : ⦋p⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk f

lemma epi_homOf (f : {f : Fin (p + 1) →o Fin (k + 1) // Function.Surjective f}) :
    Epi (homOf f.1) :=
  SimplexCategory.epi_iff_surjective.2 f.2

open SimplicialObject.Splitting in
/-- The element of `IndexSet (op ⦋p⦌)` given by a monotone surjection. -/
def indexSetMk (f : {f : Fin (p + 1) →o Fin (k + 1) // Function.Surjective f}) :
    {A : IndexSet (op ⦋p⦌) // A.1.unop.len = k} :=
  haveI := epi_homOf f
  ⟨IndexSet.mk (homOf f.1), rfl⟩

open SimplicialObject.Splitting in
/-- The elements of `IndexSet (op ⦋p⦌)` of length `k` correspond to monotone surjections. -/
noncomputable def indexSetEquiv : {A : IndexSet (op ⦋p⦌) // A.1.unop.len = k} ≃
    {f : Fin (p + 1) →o Fin (k + 1) // Function.Surjective f} := by
  refine (Equiv.ofBijective indexSetMk ⟨?_, ?_⟩).symm
  · intro f g h
    have h' := congrArg Subtype.val h
    obtain ⟨-, h''⟩ := Sigma.mk.inj_iff.1 h'
    have h3 : (indexSetMk f).1.2 = (indexSetMk g).1.2 := eq_of_heq h''
    have h4 := congrArg Subtype.val h3
    change homOf f.1 = homOf g.1 at h4
    exact Subtype.ext (congrArg SimplexCategory.Hom.toOrderHom h4)
  · rintro ⟨⟨⟨⟨k'⟩⟩, α, hα⟩, hk⟩
    change k' = k at hk
    subst hk
    refine ⟨⟨α.toOrderHom, SimplexCategory.epi_iff_surjective.1 hα⟩, ?_⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    rfl

open SimplicialObject.Splitting in
theorem card_indexSet_len :
    Fintype.card {A : IndexSet (op ⦋p⦌) // A.1.unop.len = k} = p.choose k := by
  rw [Fintype.card_congr indexSetEquiv, card_surj]

end StableAdams.ConnectiveComplexKTheory.EpiCount

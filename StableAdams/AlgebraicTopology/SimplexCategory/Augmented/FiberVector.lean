module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Fibre vectors: the combinatorics of the augmented simplex category

A weakly increasing map `θ : Fin p → Fin q` is recorded by its vector of fibre sizes
`(#θ⁻¹(0), …, #θ⁻¹(q-1))` (`fibV`), an element of `FV q` whose total is `p` (`fsum_fibV`).
Composition of monotone maps corresponds to `FV.comp`, which groups consecutive entries
(`fibV_comp`). This is the bookkeeping used to let the normalized free resolution act by all
simplicial operators (`NormalizedFreeResolution.FreeRes`).
-/

open Finset

namespace StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution

/-- Length-indexed vectors of natural numbers (fibre sizes), first entry outermost. -/
inductive FV : ℕ → Type
  | nil : FV 0
  | cons {q : ℕ} (k : ℕ) (L : FV q) : FV (q + 1)

namespace FV

/-- The total of the entries. -/
def fsum : {q : ℕ} → FV q → ℕ
  | _, .nil => 0
  | _, .cons k L => L.fsum + k

@[simp] lemma fsum_nil : (FV.nil).fsum = 0 := rfl
@[simp] lemma fsum_cons {q : ℕ} (k : ℕ) (L : FV q) : (L.cons k).fsum = L.fsum + k := rfl

/-- Split off the first `μ` entries. -/
def split : (μ : ℕ) → {s : ℕ} → FV (s + μ) → FV μ × FV s
  | 0, _, L => (.nil, L)
  | μ + 1, _, .cons k L => ((split μ L).1.cons k, (split μ L).2)

lemma fsum_split : ∀ (μ : ℕ) {s : ℕ} (L : FV (s + μ)),
    L.fsum = (L.split μ).2.fsum + (L.split μ).1.fsum
  | 0, _, L => rfl
  | μ + 1, _, .cons k L => by
    change L.fsum + k = (L.split μ).2.fsum + ((L.split μ).1.fsum + k)
    rw [fsum_split μ L]; omega

/-- Grouping: the entries of `L` are summed in consecutive blocks of the sizes recorded by `M`. -/
def comp : {r : ℕ} → (M : FV r) → FV M.fsum → FV r
  | _, .nil, _ => .nil
  | _, .cons μ M, L => .cons (L.split μ).1.fsum (M.comp (L.split μ).2)

lemma fsum_comp : ∀ {r : ℕ} (M : FV r) (L : FV M.fsum), (M.comp L).fsum = L.fsum
  | _, .nil, .nil => rfl
  | _, .cons μ M, L => by
    change (M.comp (L.split μ).2).fsum + (L.split μ).1.fsum = L.fsum
    rw [fsum_comp M]
    exact (fsum_split μ (s := M.fsum) L).symm

/-- The vector `(1, …, 1)`. -/
def idV : (n : ℕ) → FV n
  | 0 => .nil
  | n + 1 => (idV n).cons 1

lemma fsum_idV : ∀ n : ℕ, (idV n).fsum = n
  | 0 => rfl
  | n + 1 => by change (idV n).fsum + 1 = n + 1; rw [fsum_idV n]

/-- The vector with entries `c 0, …, c (q-1)`. -/
def ofN : (q : ℕ) → (ℕ → ℕ) → FV q
  | 0, _ => .nil
  | q + 1, c => (ofN q fun i => c (i + 1)).cons (c 0)

lemma ofN_congr : ∀ (q : ℕ) {c c' : ℕ → ℕ}, (∀ i < q, c i = c' i) → ofN q c = ofN q c'
  | 0, _, _, _ => rfl
  | q + 1, c, c', h => by
    change (ofN q fun i => c (i + 1)).cons (c 0) = (ofN q fun i => c' (i + 1)).cons (c' 0)
    rw [h 0 (by omega), ofN_congr q fun i hi => h (i + 1) (by omega)]

lemma fsum_ofN : ∀ (q : ℕ) (c : ℕ → ℕ), (ofN q c).fsum = ∑ i ∈ range q, c i
  | 0, _ => rfl
  | q + 1, c => by
    change (ofN q fun i => c (i + 1)).fsum + c 0 = _
    rw [fsum_ofN q, Finset.sum_range_succ']

lemma ofN_one : ∀ n : ℕ, ofN n (fun _ => 1) = idV n
  | 0 => rfl
  | n + 1 => by change (ofN n fun _ => 1).cons 1 = (idV n).cons 1; rw [ofN_one n]

lemma split_ofN : ∀ (μ s : ℕ) (c : ℕ → ℕ),
    (ofN (s + μ) c).split μ = (ofN μ c, ofN s fun i => c (i + μ))
  | 0, s, c => by
    change (FV.nil, ofN s c) = _
    rw [ofN_congr s (c := c) (c' := fun i => c (i + 0)) fun i _ => rfl]; rfl
  | μ + 1, s, c => by
    change (((ofN (s + μ) fun i => c (i + 1)).split μ).1.cons (c 0),
      ((ofN (s + μ) fun i => c (i + 1)).split μ).2) = _
    rw [split_ofN μ s]
    change (_, _) = ((ofN μ fun i => c (i + 1)).cons (c 0), _)
    congr 1

/-- Transport along an equality of lengths. -/
def cast {q q' : ℕ} (h : q = q') (L : FV q) : FV q' := h ▸ L

@[simp] lemma cast_rfl {q : ℕ} (L : FV q) : L.cast rfl = L := rfl

lemma cast_ofN {q q' : ℕ} (h : q = q') (c : ℕ → ℕ) : (ofN q c).cast h = ofN q' c := by
  subst h; rfl

lemma fsum_cast {q q' : ℕ} (h : q = q') (L : FV q) : (L.cast h).fsum = L.fsum := by
  subst h; rfl

/-- The partial sums `P d j = d 0 + ⋯ + d (j-1)`. -/
def psum (d : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, d i

/-- The block sums: entry `j` sums `c` over the `j`-th block `[P d j, P d j + d j)`. -/
def compN (d c : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Ico (psum d j) (psum d j + d j), c i

lemma comp_ofN : ∀ (r : ℕ) (d : ℕ → ℕ) (q : ℕ) (c : ℕ → ℕ) (h : q = (ofN r d).fsum),
    (ofN r d).comp ((ofN q c).cast h) = ofN r (compN d c)
  | 0, _, _, _, _ => rfl
  | r + 1, d, q, c, h => by
    rw [cast_ofN]
    change ((ofN r fun i => d (i + 1)).cons (d 0)).comp
      (ofN ((ofN r fun i => d (i + 1)).fsum + d 0) c) = _
    change FV.cons ((ofN _ c).split (d 0)).1.fsum ((ofN r fun i => d (i + 1)).comp
      ((ofN _ c).split (d 0)).2) = _
    rw [split_ofN]
    have ih := comp_ofN r (fun i => d (i + 1)) _ (fun i => c (i + d 0)) rfl
    rw [cast_rfl] at ih
    change _ = (ofN r fun i => compN d c (i + 1)).cons (compN d c 0)
    rw [ih, fsum_ofN]
    congr 1
    · simp only [compN, psum, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [Finset.range_eq_Ico]
    · refine ofN_congr r fun j _ => ?_
      simp only [compN, psum]
      rw [Finset.sum_Ico_add' c, Finset.sum_range_succ' d j]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      congr 1
      omega

/-! ### Fibre vectors of monotone maps -/

/-- The fibre sizes of `θ : Fin p → Fin q`. -/
def cnt {p q : ℕ} (θ : Fin p → Fin q) (j : ℕ) : ℕ := #{i | (θ i).val = j}

/-- **The fibre vector** of `θ`. -/
def fibV {p q : ℕ} (θ : Fin p → Fin q) : FV q := ofN q (cnt θ)

lemma sum_cnt {p q : ℕ} (θ : Fin p → Fin q) (j : ℕ) :
    ∑ i ∈ range j, cnt θ i = #{i | (θ i).val < j} := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, cnt]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2; omega

lemma fsum_fibV {p q : ℕ} (θ : Fin p → Fin q) : (fibV θ).fsum = p := by
  rw [fibV, fsum_ofN, sum_cnt]
  rw [Finset.filter_true_of_mem fun i _ => (θ i).isLt, Finset.card_univ, Fintype.card_fin]

lemma cnt_comp {p q r : ℕ} {θ : Fin p → Fin q} {φ : Fin q → Fin r} (hφ : Monotone φ)
    (j : ℕ) : cnt (φ ∘ θ) j = compN (cnt φ) (cnt θ) j := by
  simp only [compN, psum, sum_cnt]
  have hhi : #{k | (φ k).val < j} + cnt φ j = #{k | (φ k).val < j + 1} := by
    rw [← sum_cnt, ← sum_cnt, Finset.sum_range_succ]
  rw [hhi]
  -- the fibre `φ⁻¹(j)` is the interval `[#{φ < j}, #{φ < j+1})`
  have hfib : ∀ k : Fin q, (φ k).val = j ↔
      #{k | (φ k).val < j} ≤ k.val ∧ k.val < #{k | (φ k).val < j + 1} := fun k => by
    rw [← lt_card_iff' hφ, ← not_lt, ← lt_card_iff' hφ]; omega
  rw [cnt, Finset.card_eq_sum_card_fiberwise (f := θ) (t := univ.filter fun k => (φ k).val = j)
    (fun i hi => by simpa using hi)]
  have hinner : ∀ k ∈ univ.filter (fun k : Fin q => (φ k).val = j),
      #{i ∈ univ.filter (fun i => ((φ ∘ θ) i).val = j) | θ i = k} = cnt θ k.val := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [cnt, Finset.filter_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · intro h
      have : θ i = k := Fin.ext h
      exact ⟨by rw [this, hk], this⟩
  rw [Finset.sum_congr rfl hinner]
  rw [show (∑ x ∈ univ.filter (fun k : Fin q => (φ k).val = j), cnt θ x.val) =
      ∑ n ∈ (univ.filter (fun k : Fin q => (φ k).val = j)).map Fin.valEmbedding, cnt θ n from
    (Finset.sum_map (univ.filter (fun k : Fin q => (φ k).val = j)) Fin.valEmbedding
      (fun n => cnt θ n)).symm]
  congr 1
  ext n
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact (hfib k).1 hk
  · rintro ⟨h1, h2⟩
    have hq : #{k | (φ k).val < j + 1} ≤ q := (card_filter_le _ _).trans (by simp)
    exact ⟨⟨n, by omega⟩, (hfib ⟨n, by omega⟩).2 ⟨h1, h2⟩, rfl⟩
where
  lt_card_iff' {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f) (k : ℕ) (j : Fin m) :
      (f j).val < k ↔ j.val < (Finset.univ.filter fun i : Fin m => (f i).val < k).card := by
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin m => (f i).val < k := by
        intro i hi
        simp only [Finset.mem_Iic] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hf hi) hj
      have := Finset.card_le_card hsub
      simp only [Fin.card_Iic] at this
      omega
    · intro hj
      by_contra hk
      have hsub : (Finset.univ.filter fun i : Fin m => (f i).val < k) ⊆ Finset.Iio j := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_Iio]
        by_contra hij
        exact hk (lt_of_le_of_lt (hf (not_lt.1 hij)) hi)
      have := Finset.card_le_card hsub
      simp only [Fin.card_Iio] at this
      omega

/-- **Fibre vectors of composites** group the fibre vector of the first map along the fibres of
the second. -/
theorem fibV_comp {p q r : ℕ} (θ : Fin p → Fin q) {φ : Fin q → Fin r} (hφ : Monotone φ) :
    fibV (φ ∘ θ) = (fibV φ).comp ((fibV θ).cast (fsum_fibV φ).symm) := by
  unfold fibV
  rw [comp_ofN]
  exact ofN_congr r fun j _ => cnt_comp hφ j

end FV

end StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution

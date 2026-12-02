module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Shuffles of pointed maps, inflation and block sums

The combinatorics of May's construction of a Γ-space from a permutative category, in the matrix
form of *May's construction in matrix form*. A pointed map `d : m → n` is a function
`Fin (m + 1) → Fin (n + 1)` (basepoint `0`); a permutation of `Fin k` sends an element to its
position, and permutations compose as functions (`σ * τ = σ ∘ τ`), so a diagrammatic matrix product
`P · P'` is `P' * P`.

* `Equiv.Perm.inflate Q n`: the permutation `Q` of `k` blocks inflated to whole blocks of sizes `n`
  (`Q^[n]`), sending the `i`-th element of block `a` to the `i`-th element of block `Q a`;
  `Equiv.Perm.inflate_inflate`: `(Q^[n])^[I] = Q^[n(I)]`.
* `Equiv.Perm.blockSum n τ`: the block sum `τ₀ ⊕ ⋯ ⊕ τ_{k-1}` (and `blockSum₂` for two blocks).
* `Equiv.Perm.blockSwap i j`: the symmetry `σ_{i,j}`, with `σ_{i,j} σ_{j,i} = 1` and the hexagon.
* `FinPt.shuffle d`: the shuffle of a pointed map, listing `d⁻¹(1), …, d⁻¹(n), d⁻¹(0) ∖ 0`, each
  fibre increasing; it is the unique such permutation (`FinPt.eq_shuffle_iff`).
* `FinPt.fibreSort d S`: the permutation `σ_d(S)` of Lemma 3.8, the shuffle of `ρ_S ∘ d` restricted
  to `d^*S`; `FinPt.fibreSort_comp` is the cocycle identity
  `σ_{c∘d}(S) = (⊕_{s ∈ S ∖ 0} σ_d(c^*{0, s}))⁻¹ * σ_c(S)^[d] * σ_d(c^*S)`.
* `rigidImage d b₀ I U`: the graded rigid image `d_I(U)` of Definition 3.9, and Lemma 3.10,
  `(c ∘ d)_I = c_{d(I)} ∘ d_I` (`rigidImage_comp`).
-/

open Finset

namespace Equiv.Perm

/-! ### Block positions -/

/-- The offset of the `a`-th block: the total size of the blocks before it. -/
lemma val_finSigmaFinEquiv {k : ℕ} {n : Fin k → ℕ} (x : Σ a, Fin (n a)) :
    (finSigmaFinEquiv x : ℕ) = ∑ b ∈ univ.filter (· < x.1), n b + x.2 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  have : univ.filter (· < x.1) = univ.map (Fin.castLEEmb x.1.2.le) := by
    ext b
    simp only [mem_map, mem_univ, true_and, Fin.castLEEmb_apply, mem_filter]
    refine ⟨fun h => ⟨⟨b, h⟩, rfl⟩, ?_⟩
    rintro ⟨c, rfl⟩
    exact c.2
  rw [this, Finset.sum_map]
  rfl

/-- Positions in earlier blocks come first. -/
lemma finSigmaFinEquiv_lt_of_fst_lt {k : ℕ} {n : Fin k → ℕ} {x y : Σ a, Fin (n a)}
    (h : x.1 < y.1) : finSigmaFinEquiv x < finSigmaFinEquiv y := by
  rw [Fin.lt_def, val_finSigmaFinEquiv, val_finSigmaFinEquiv]
  have hsub : insert x.1 (univ.filter (· < x.1)) ⊆ univ.filter (· < y.1) := by
    intro b hb
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
    rcases hb with rfl | hb
    · exact h
    · exact hb.trans h
  have := Finset.sum_le_sum_of_subset (f := n) hsub
  rw [Finset.sum_insert (by simp)] at this
  have := x.2.2
  omega

/-- Within one block the order is the order of the block. -/
lemma finSigmaFinEquiv_lt_finSigmaFinEquiv_iff {k : ℕ} {n : Fin k → ℕ} {a : Fin k}
    {i j : Fin (n a)} :
    finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a)) < finSigmaFinEquiv ⟨a, j⟩ ↔ i < j := by
  rw [Fin.lt_def, val_finSigmaFinEquiv, val_finSigmaFinEquiv, Fin.lt_def]
  dsimp only
  omega

/-- Reindexing a sum along a permutation. -/
lemma sum_comp_symm {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) : ∑ a, n (Q.symm a) = ∑ a, n a :=
  Equiv.sum_comp Q.symm n

/-! ### Inflation -/

/-- The **inflation** `Q^[n]` of a permutation `Q` of `k` blocks of sizes `n`: the block
permutation sending the `i`-th element of block `a` to the `i`-th element of block `Q a` (whose
sizes are `n ∘ Q⁻¹`). -/
def inflate {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) : Perm (Fin (∑ a, n a)) :=
  ((finCongr (sum_comp_symm Q n)).symm.trans (finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrLeft (β := fun b => Fin (n b)) Q.symm).trans finSigmaFinEquiv))).symm

lemma inflate_symm_apply {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) (a : Fin k)
    (i : Fin (n (Q.symm a))) :
    (inflate Q n).symm (Fin.cast (sum_comp_symm Q n)
        (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n (Q.symm a))))) =
      finSigmaFinEquiv (⟨Q.symm a, i⟩ : Σ b, Fin (n b)) := by
  simp [inflate]

/-- The inflation moves the `i`-th element of block `a` to the `i`-th element of block `Q a`. -/
lemma inflate_apply {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) (a : Fin k) (i : Fin (n a)) :
    inflate Q n (finSigmaFinEquiv (⟨a, i⟩ : Σ b, Fin (n b))) =
      Fin.cast (sum_comp_symm Q n)
        (finSigmaFinEquiv (⟨Q a, Fin.cast (by simp) i⟩ : Σ b, Fin (n (Q.symm b)))) := by
  rw [← Equiv.eq_symm_apply, inflate_symm_apply]
  have h : Q.symm (Q a) = a := Q.symm_apply_apply a
  congr 1
  rw [Sigma.mk.injEq]
  exact ⟨h.symm, (Fin.heq_ext_iff (by rw [h])).2 rfl⟩

lemma val_inflate {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) (a : Fin k) (i : Fin (n a)) :
    (inflate Q n (finSigmaFinEquiv (⟨a, i⟩ : Σ b, Fin (n b))) : ℕ) =
      ∑ b ∈ univ.filter (· < Q a), n (Q.symm b) + i := by
  rw [inflate_apply, Fin.val_cast, val_finSigmaFinEquiv]
  rfl

/-! ### Inflations compose -/

/-- Summing over the positions before `⟨a, i⟩`: the whole earlier blocks, then the beginning of
block `a`. -/
lemma sum_filter_lt_finSigmaFinEquiv {M : Type*} [AddCommMonoid M] {k : ℕ} {n : Fin k → ℕ}
    (f : Fin (∑ a, n a) → M) (a : Fin k) (i : Fin (n a)) :
    ∑ c ∈ univ.filter (· < finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))), f c =
      ∑ a' ∈ univ.filter (· < a), ∑ j : Fin (n a'), f (finSigmaFinEquiv ⟨a', j⟩) +
        ∑ j ∈ univ.filter (· < i), f (finSigmaFinEquiv ⟨a, j⟩) := by
  set x := finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))
  have hsig : ∑ c ∈ univ.filter (· < x), f c =
      ∑ a', ∑ j : Fin (n a'), if finSigmaFinEquiv ⟨a', j⟩ < x then f (finSigmaFinEquiv ⟨a', j⟩)
        else 0 := by
    rw [sum_filter, ← Fintype.sum_sigma (fun y : Σ a, Fin (n a) =>
      if finSigmaFinEquiv y < x then f (finSigmaFinEquiv y) else 0)]
    exact (Fintype.sum_equiv finSigmaFinEquiv _ _ (fun _ => rfl)).symm
  rw [hsig, ← sum_filter_add_sum_filter_not univ (· < a)]
  congr 1
  · refine sum_congr rfl fun a' ha' => sum_congr rfl fun j _ => if_pos ?_
    exact finSigmaFinEquiv_lt_of_fst_lt (mem_filter.1 ha').2
  · rw [← sum_filter_add_sum_filter_not _ (· = a), filter_filter]
    have h1 : (univ.filter fun a' => ¬a' < a ∧ a' = a) = {a} := by
      ext a'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ lt_irrefl _, h⟩⟩
    have h2 : ∑ a' ∈ (univ.filter fun a' => ¬a' < a).filter (fun a' => ¬a' = a),
        ∑ j : Fin (n a'), (if finSigmaFinEquiv ⟨a', j⟩ < x then f (finSigmaFinEquiv ⟨a', j⟩)
          else 0) = 0 := by
      refine sum_eq_zero fun a' ha' => sum_eq_zero fun j _ => if_neg ?_
      simp only [mem_filter, mem_univ, true_and] at ha'
      have : a < a' := lt_of_le_of_ne (not_lt.1 ha'.1) (Ne.symm ha'.2)

      exact not_lt.2 (finSigmaFinEquiv_lt_of_fst_lt (x := ⟨a, i⟩) (y := ⟨a', j⟩) this).le
    rw [h1, sum_singleton, h2, add_zero, sum_filter]
    exact sum_congr rfl fun j _ => by
      simp only [x, finSigmaFinEquiv_lt_finSigmaFinEquiv_iff]

/-- The block sizes `d(I)`: the total size of the sub-blocks of each block. -/
abbrev pushSizes {k : ℕ} (n : Fin k → ℕ) (I : Fin (∑ a, n a) → ℕ) (a : Fin k) : ℕ :=
  ∑ i : Fin (n a), I (finSigmaFinEquiv ⟨a, i⟩)

lemma sum_pushSizes {k : ℕ} (n : Fin k → ℕ) (I : Fin (∑ a, n a) → ℕ) :
    ∑ c, I c = ∑ a, pushSizes n I a := by
  rw [← Fintype.sum_sigma (fun x : Σ a, Fin (n a) => I (finSigmaFinEquiv x))]
  exact (Fintype.sum_equiv finSigmaFinEquiv _ _ (fun _ => rfl)).symm

private lemma sum_filter_lt_congr {k : ℕ} (n : Fin k → ℕ) (g : (Σ a, Fin (n a)) → ℕ)
    {a₁ a : Fin k} (h : a₁ = a) (i₁ : Fin (n a₁)) (i : Fin (n a)) (hi : (i₁ : ℕ) = i) :
    ∑ j ∈ univ.filter (· < i₁), g ⟨a₁, j⟩ = ∑ j ∈ univ.filter (· < i), g ⟨a, j⟩ := by
  subst h
  rw [Fin.ext hi]

/-- **Inflations compose**: `(Q^[n])^[I] = Q^[n(I)]`, where `n(I)` gives each block the total size
of its sub-blocks. -/
theorem inflate_inflate {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) (I : Fin (∑ a, n a) → ℕ) :
    inflate (inflate Q n) I =
      (finCongr (sum_pushSizes n I)).symm.permCongr (inflate Q (pushSizes n I)) := by
  refine Equiv.ext fun x => Fin.ext ?_
  obtain ⟨⟨y, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨a, i⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  -- the right-hand side
  have hz : (∑ j ∈ univ.filter (· < i), I (finSigmaFinEquiv ⟨a, j⟩) + l : ℕ) <
      pushSizes n I a := by
    have hsub : insert i (univ.filter (· < i)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset (f := fun j => I (finSigmaFinEquiv (⟨a, j⟩ : Σ a, Fin (n a))))
      hsub
    rw [sum_insert (by simp)] at this
    have := l.2
    simp only [pushSizes]
    omega
  have hx : Fin.cast (sum_pushSizes n I)
      (finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨a, i⟩, l⟩ : Σ c, Fin (I c))) =
      finSigmaFinEquiv (⟨a, ⟨_, hz⟩⟩ : Σ a, Fin (pushSizes n I a)) := by
    refine Fin.ext ?_
    rw [Fin.val_cast, val_finSigmaFinEquiv, val_finSigmaFinEquiv, sum_filter_lt_finSigmaFinEquiv]
    simp only [pushSizes]
    omega
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply, Fin.val_cast]
  rw [hx, val_inflate, val_inflate, inflate_apply]
  -- the left-hand side: reindex the sum over the positions before the image block
  have hcast : ∑ c ∈ univ.filter (· < Fin.cast (sum_comp_symm Q n)
        (finSigmaFinEquiv (⟨Q a, Fin.cast (by simp) i⟩ : Σ b, Fin (n (Q.symm b))))),
        I ((inflate Q n).symm c) =
      ∑ c ∈ univ.filter (· < finSigmaFinEquiv (⟨Q a, Fin.cast (by simp) i⟩ :
          Σ b, Fin (n (Q.symm b)))),
        I ((inflate Q n).symm (Fin.cast (sum_comp_symm Q n) c)) := by
    refine (sum_equiv (finCongr (sum_comp_symm Q n)) (fun c => ?_) (fun c _ => rfl)).symm
    simp [Fin.lt_def]
  rw [hcast, sum_filter_lt_finSigmaFinEquiv]
  simp only [inflate_symm_apply]
  rw [sum_filter_lt_congr n (fun y => I (finSigmaFinEquiv y)) (Q.symm_apply_apply a) _ i
    (by simp)]
  simp only [pushSizes]
  omega

/-! ### Block sums -/

/-- The **block sum** `τ₀ ⊕ ⋯ ⊕ τ_{k-1}` of permutations of blocks of sizes `n`, acting inside
each block. -/
def blockSum {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) : Perm (Fin (∑ a, n a)) :=
  (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight τ)).trans finSigmaFinEquiv

@[simp] lemma blockSum_apply {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) (a : Fin k)
    (i : Fin (n a)) :
    blockSum n τ (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))) =
      finSigmaFinEquiv (⟨a, τ a i⟩ : Σ a, Fin (n a)) := by
  simp [blockSum, Equiv.sigmaCongrRight]

lemma blockSum_symm_apply {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) (a : Fin k)
    (i : Fin (n a)) :
    (blockSum n τ).symm (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))) =
      finSigmaFinEquiv (⟨a, (τ a).symm i⟩ : Σ a, Fin (n a)) := by
  simp [blockSum, Equiv.sigmaCongrRight]

/-- The block sum `σ ⊕ τ` of two permutations, on `Fin (i + j)`. -/
abbrev blockSum₂ {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) : Perm (Fin (i + j)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

@[simp] lemma blockSum₂_castAdd {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (r : Fin i) :
    blockSum₂ σ τ (Fin.castAdd j r) = Fin.castAdd j (σ r) := by
  simp [Equiv.permCongr_apply]

@[simp] lemma blockSum₂_natAdd {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (r : Fin j) :
    blockSum₂ σ τ (Fin.natAdd i r) = Fin.natAdd i (τ r) := by
  simp [Equiv.permCongr_apply]


lemma val_finSumFinEquiv_sumMap {i j i' j' : ℕ} (f : Fin i → Fin i') (g : Fin j → Fin j')
    (x : Fin (i + j)) :
    (finSumFinEquiv (Sum.map f g (finSumFinEquiv.symm x)) : ℕ) =
      if h : (x : ℕ) < i then (f ⟨x, h⟩ : ℕ) else i' + g ⟨x - i, by omega⟩ := by
  induction x using Fin.addCases with
  | left a => simp [a.2]
  | right b => simp

lemma val_blockSum₂ {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (x : Fin (i + j)) :
    (blockSum₂ σ τ x : ℕ) =
      if h : (x : ℕ) < i then (σ ⟨x, h⟩ : ℕ) else i + τ ⟨x - i, by omega⟩ :=
  val_finSumFinEquiv_sumMap σ τ x

/-! ### The block swap -/

/-- The **block swap** `σ_{i,j}` of `Fin (i + j)`: the first block (of size `i`) moves behind the
second (of size `j`); its matrix, with rows indexed by the source, is `[[0, I_i], [I_j, 0]]`. -/
def blockSwap (i j : ℕ) : Perm (Fin (i + j)) :=
  finAddFlip.trans (finCongr (Nat.add_comm j i))

lemma val_blockSwap (i j : ℕ) (x : Fin (i + j)) :
    (blockSwap i j x : ℕ) = if (x : ℕ) < i then x + j else x - i := by
  induction x using Fin.addCases with
  | left a => simp [blockSwap, a.2, Nat.add_comm]
  | right b => simp [blockSwap]

/-- The block swap is an involution up to the order of the blocks: `σ_{i,j} σ_{j,i} = 1` in the
diagrammatic order. -/
theorem blockSwap_mul_blockSwap (i j : ℕ) :
    (finCongr (Nat.add_comm j i)).permCongr (blockSwap j i) * blockSwap i j = 1 := by
  refine Equiv.ext fun x => Fin.ext ?_
  simp only [Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
    val_blockSwap, Perm.one_apply]
  split_ifs <;> omega

/-- **The hexagon** for block swaps: `σ_{i+j,k} = (I_i ⊕ σ_{j,k})(σ_{i,k} ⊕ I_j)` in the
diagrammatic order. -/
theorem blockSwap_add_left (i j k : ℕ) :
    blockSwap (i + j) k =
      (finCongr (by omega)).permCongr (blockSum₂ (blockSwap i k) (1 : Perm (Fin j))) *
        (finCongr (Nat.add_assoc i j k).symm).permCongr
          (blockSum₂ (1 : Perm (Fin i)) (blockSwap j k)) := by
  refine Equiv.ext fun x => Fin.ext ?_
  simp only [Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
    val_blockSwap, Equiv.sumCongr_apply, val_finSumFinEquiv_sumMap, Perm.coe_one, id_eq]
  split_ifs <;> omega

end Equiv.Perm

namespace StableAdams.GammaSpaceHomotopyTheory.FinPt

open Equiv Finset

/-! ### Stable sorting -/

section StableSort

variable {k : ℕ} {β : Type*} [LinearOrder β] (κ : Fin k → β)

/-- The inverse of `Tuple.sort κ` sends an index to its position in the list of indices ordered
by `(κ i, i)`. -/
theorem sort_symm_lt_sort_symm_iff (i j : Fin k) :
    (Tuple.sort κ).symm i < (Tuple.sort κ).symm j ↔ toLex (κ i, i) < toLex (κ j, j) := by
  have h := (Tuple.eq_sort_iff'.1 (rfl : Tuple.sort κ = Tuple.sort κ)).lt_iff_lt
    (a := (Tuple.sort κ).symm i) (b := (Tuple.sort κ).symm j)
  rw [← h]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Iff.rfl

/-- **Uniqueness of the stable sort**: a permutation listing the indices by `(κ i, i)` is the
inverse of `Tuple.sort κ`. -/
theorem eq_sort_symm_iff (π : Perm (Fin k)) :
    π = (Tuple.sort κ).symm ↔ ∀ i j, toLex (κ i, i) < toLex (κ j, j) → π i < π j := by
  constructor
  · rintro rfl i j h
    exact (sort_symm_lt_sort_symm_iff κ i j).2 h
  · intro h
    suffices hs : π.symm = Tuple.sort κ by rw [← hs, Equiv.symm_symm]
    refine Tuple.eq_sort_iff'.2 fun p q hpq => ?_
    change toLex (κ (π.symm p), π.symm p) < toLex (κ (π.symm q), π.symm q)
    rcases lt_trichotomy (toLex (κ (π.symm p), π.symm p)) (toLex (κ (π.symm q), π.symm q)) with
      hlt | heq | hgt
    · exact hlt
    · have : π.symm p = π.symm q := by simpa using congrArg (fun x => (ofLex x).2) heq
      exact absurd (π.symm.injective this) hpq.ne
    · have := h _ _ hgt
      simp only [Equiv.apply_symm_apply] at this
      exact absurd this (not_lt.2 hpq.le)

/-- The position of an index is the number of indices listed before it. -/
theorem val_sort_symm (i : Fin k) :
    ((Tuple.sort κ).symm i : ℕ) =
      (univ.filter fun j => toLex (κ j, j) < toLex (κ i, i)).card := by
  have hmap : univ.filter (· < (Tuple.sort κ).symm i) =
      (univ.filter fun j => toLex (κ j, j) < toLex (κ i, i)).map
        (Tuple.sort κ).symm.toEmbedding := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hp
      refine ⟨Tuple.sort κ p, ?_, (Tuple.sort κ).symm_apply_apply p⟩
      rw [← sort_symm_lt_sort_symm_iff, Equiv.symm_apply_apply]
      exact hp
    · rintro ⟨j, hj, rfl⟩
      exact (sort_symm_lt_sort_symm_iff κ j i).2 hj
  rw [← card_map, ← hmap, ← Fin.card_Iio]
  congr 1
  ext
  simp

end StableSort

/-! ### Ranks in a finite set -/

section Rank

variable {α γ : Type*} [LinearOrder α]

/-- The rank of `x` in `T`: the number of elements of `T` below `x`. -/
def rk (T : Finset α) (x : α) : ℕ := (T.filter (· < x)).card

lemma rk_lt_card {T : Finset α} {x : α} (hx : x ∈ T) : rk T x < T.card :=
  card_lt_card (filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)

lemma rk_le_rk {T : Finset α} {x y : α} (h : x ≤ y) : rk T x ≤ rk T y :=
  card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans_le h⟩

lemma rk_lt_rk {T : Finset α} {x y : α} (hx : x ∈ T) (h : x < y) : rk T x < rk T y := by
  refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  · have := hsub (mem_filter.2 ⟨hx, h⟩)
    simp at this

lemma rk_lt_rk_iff {T : Finset α} {x y : α} (hx : x ∈ T) : rk T x < rk T y ↔ x < y :=
  ⟨fun h => lt_of_not_ge fun h' => (rk_le_rk h').not_gt h, rk_lt_rk hx⟩

lemma eq_of_rk_eq {T : Finset α} {x y : α} (hx : x ∈ T) (hy : y ∈ T) (h : rk T x = rk T y) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (rk_lt_rk hx hlt).ne
  · exact heq
  · exact absurd h (rk_lt_rk hy hgt).ne'

/-- The rank of `x ∈ T`, as a position in `T`. -/
def rkFin (T : Finset α) {x : α} (hx : x ∈ T) : Fin T.card := ⟨rk T x, rk_lt_card hx⟩

lemma rk_orderEmbOfFin (T : Finset α) (a : Fin T.card) : rk T (T.orderEmbOfFin rfl a) = a := by
  have : T.filter (· < T.orderEmbOfFin rfl a) =
      (univ.filter (· < a)).map (T.orderEmbOfFin rfl).toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have : x ∈ Set.range (T.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨b, rfl⟩ := this
      exact ⟨b, (OrderEmbedding.lt_iff_lt _).1 hlt, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨orderEmbOfFin_mem T rfl b, (OrderEmbedding.lt_iff_lt _).2 hb⟩
  rw [rk, this, card_map, ← Fin.card_Iio]
  congr 1
  ext
  simp

lemma orderEmbOfFin_rkFin (T : Finset α) {x : α} (hx : x ∈ T) :
    T.orderEmbOfFin rfl (rkFin T hx) = x :=
  eq_of_rk_eq (orderEmbOfFin_mem T rfl _) hx (rk_orderEmbOfFin T _)

lemma rkFin_orderEmbOfFin (T : Finset α) (a : Fin T.card) :
    rkFin T (orderEmbOfFin_mem T rfl a) = a :=
  Fin.ext (rk_orderEmbOfFin T a)

/-- **Fibrewise count**: the elements of `X` lying over the first `a` elements of `Y`. -/
lemma sum_card_filter_orderEmbOfFin (X : Finset γ) (Y : Finset α) (g : γ → α)
    (hg : ∀ x ∈ X, g x ∈ Y) (a : ℕ) :
    ∑ b ∈ univ.filter (fun b : Fin Y.card => (b : ℕ) < a),
        (X.filter fun x => g x = Y.orderEmbOfFin rfl b).card =
      (X.filter fun x => rk Y (g x) < a).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => rk Y (g x))
    (t := (univ.filter (fun b : Fin Y.card => (b : ℕ) < a)).map Fin.valEmbedding)
    (fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      exact mem_map.2 ⟨⟨_, rk_lt_card (hg x hx1)⟩, mem_filter.2 ⟨mem_univ _, hx2⟩, rfl⟩),
    sum_map]
  refine sum_congr rfl fun b hb => ?_
  simp only [mem_filter, mem_univ, true_and] at hb
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rw [h, rk_orderEmbOfFin]
    exact ⟨⟨hx, hb⟩, rfl⟩
  · rintro ⟨⟨hx, -⟩, h⟩
    refine ⟨hx, eq_of_rk_eq (hg x hx) (orderEmbOfFin_mem Y rfl b) ?_⟩
    rw [rk_orderEmbOfFin, h]
    rfl

end Rank

/-! ### The shuffle of a pointed map -/

section Shuffle

variable {m n p : ℕ}

/-- The sorting key of a pointed map `d : m → n` at a nonbase `t`: the fibres are ordered
`1, …, n`, then `0`. -/
def shuffleKey (d : Fin (m + 1) → Fin (n + 1)) (t : Fin m) : ℕ :=
  if d t.succ = 0 then n + 1 else d t.succ

/-- The **shuffle** `π_d` of a pointed map `d : m → n`: the position of each nonbase `t` in the
list `d⁻¹(1), …, d⁻¹(n), d⁻¹(0) ∖ 0`, each fibre in increasing order. -/
def shuffle (d : Fin (m + 1) → Fin (n + 1)) : Perm (Fin m) :=
  (Tuple.sort (shuffleKey d)).symm

theorem shuffle_lt_shuffle_iff (d : Fin (m + 1) → Fin (n + 1)) (i j : Fin m) :
    shuffle d i < shuffle d j ↔ toLex (shuffleKey d i, i) < toLex (shuffleKey d j, j) :=
  sort_symm_lt_sort_symm_iff _ i j

/-- **Uniqueness of the shuffle**: it is the only permutation listing the fibres in the order
`1, …, n, 0`, increasing on every fibre. -/
theorem eq_shuffle_iff (d : Fin (m + 1) → Fin (n + 1)) (π : Perm (Fin m)) :
    π = shuffle d ↔
      ∀ i j, toLex (shuffleKey d i, i) < toLex (shuffleKey d j, j) → π i < π j :=
  eq_sort_symm_iff _ π

/-- After the shuffle the fibres are consecutive intervals in the order `1, …, n, 0`: the map
`d ∘ π_d⁻¹` is a Segal map. -/
theorem monotone_shuffleKey_comp_symm (d : Fin (m + 1) → Fin (n + 1)) :
    Monotone (shuffleKey d ∘ (shuffle d).symm) := by
  simpa [shuffle] using Tuple.monotone_sort (shuffleKey d)

/-- The nonbase part `d⁻¹(S ∖ 0) ∖ 0` of the inverse image `d^*S`. -/
def pre (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) : Finset (Fin (m + 1)) :=
  univ.filter fun t => t ≠ 0 ∧ d t ∈ S.erase 0

@[simp] lemma mem_pre {d : Fin (m + 1) → Fin (n + 1)} {S : Finset (Fin (n + 1))}
    {t : Fin (m + 1)} : t ∈ pre d S ↔ t ≠ 0 ∧ d t ∈ S.erase 0 := by
  simp [pre]

lemma pre_comp (d : Fin (m + 1) → Fin (n + 1)) {c : Fin (n + 1) → Fin (p + 1)} (hc : c 0 = 0)
    (S : Finset (Fin (p + 1))) : pre (c ∘ d) S = pre d (pre c S) := by
  ext t
  by_cases hd : d t = 0 <;> simp [hd, hc]

/-- The order-preserving inclusion `ι : d^*S → m` of the inverse image. -/
def preIncl (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    Fin ((pre d S).card + 1) → Fin (m + 1) :=
  Fin.cases 0 fun i => (pre d S).orderEmbOfFin rfl i

/-- The retraction `ρ_S : n → r` onto `S`, followed by the order-preserving relabelling
`s_k ↦ k` of `S ∖ 0 = {s₁ < ⋯ < s_r}`. -/
def retraction (S : Finset (Fin (n + 1))) : Fin (n + 1) → Fin ((S.erase 0).card + 1) :=
  fun x => if h : x ∈ S.erase 0 then (rkFin _ h).succ else 0

/-- **The permutation `σ_d(S)` of Lemma 3.8**: the shuffle of `ρ_S ∘ d` restricted to `d^*S`. It
sends the position of `t ∈ d^*S ∖ 0` (in the order of `m`) to its position in the list
`d⁻¹(s₁), …, d⁻¹(s_r)`, each fibre in the order of `m`. -/
def fibreSort (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    Perm (Fin (pre d S).card) :=
  shuffle (retraction S ∘ d ∘ preIncl d S)

lemma toLex_lt_toLex_orderEmb {k : ℕ} {α : Type*} [LinearOrder α] (e : Fin k ↪o α) (a b : ℕ)
    (i j : Fin k) : toLex (a, e i) < toLex (b, e j) ↔ toLex (a, i) < toLex (b, j) := by
  simp only [Prod.Lex.toLex_lt_toLex, e.lt_iff_lt]

/-- `σ_d(S)` is the stable sort of the nonbase part of `d^*S` by the values of `d`. -/
theorem fibreSort_eq_sort (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    fibreSort d S = (Tuple.sort fun i => (d ((pre d S).orderEmbOfFin rfl i) : ℕ)).symm := by
  rw [eq_sort_symm_iff]
  intro i j h
  rw [fibreSort, shuffle_lt_shuffle_iff]
  have hmem : ∀ i, d ((pre d S).orderEmbOfFin rfl i) ∈ S.erase 0 := fun i =>
    (mem_pre.1 (orderEmbOfFin_mem (pre d S) rfl i)).2
  have key : ∀ i, shuffleKey (retraction S ∘ d ∘ preIncl d S) i =
      rk (S.erase 0) (d ((pre d S).orderEmbOfFin rfl i)) + 1 := by
    intro i
    simp [shuffleKey, preIncl, retraction, hmem i, rkFin]
  rw [key, key]
  rcases Prod.Lex.toLex_lt_toLex.1 h with h1 | ⟨h1, h2⟩
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    have := rk_lt_rk (hmem i) (Fin.lt_def.2 h1)
    omega
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, h2⟩)
    rw [Fin.ext (h1 : _)]

/-- The position `σ_d(S)(t)` is the number of elements of `d^*S ∖ 0` before `t` in the order of
`(d t, t)`. -/
theorem val_fibreSort (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (i : Fin (pre d S).card) :
    (fibreSort d S i : ℕ) = ((pre d S).filter fun u =>
      toLex ((d u : ℕ), u) < toLex ((d ((pre d S).orderEmbOfFin rfl i) : ℕ),
        (pre d S).orderEmbOfFin rfl i)).card := by
  rw [fibreSort_eq_sort, val_sort_symm, ← card_map ((pre d S).orderEmbOfFin rfl).toEmbedding]
  congr 1
  ext u
  simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨orderEmbOfFin_mem _ rfl j, (toLex_lt_toLex_orderEmb _ _ _ _ _).2 hj⟩
  · rintro ⟨hu, hlt⟩
    refine ⟨rkFin _ hu, ?_, orderEmbOfFin_rkFin _ hu⟩
    rw [← toLex_lt_toLex_orderEmb ((pre d S).orderEmbOfFin rfl), orderEmbOfFin_rkFin]
    exact hlt

/-- **Block form of `σ_d(S)`**: the element `t` over `s ∈ S ∖ 0` goes to the block of `s`, at
its position in `d⁻¹(s)`. -/
theorem val_fibreSort_rkFin (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    {t : Fin (m + 1)} (ht : t ∈ pre d S) :
    (fibreSort d S (rkFin _ ht) : ℕ) =
      ∑ a ∈ univ.filter (fun a : Fin (S.erase 0).card => (a : ℕ) < rk (S.erase 0) (d t)),
        (pre d {(S.erase 0).orderEmbOfFin rfl a}).card + rk (pre d {d t}) t := by
  have hdt := (mem_pre.1 ht).2
  rw [val_fibreSort, orderEmbOfFin_rkFin]
  have hsplit : ((pre d S).filter fun u => toLex ((d u : ℕ), u) < toLex ((d t : ℕ), t)) =
      ((pre d S).filter fun u => rk (S.erase 0) (d u) < rk (S.erase 0) (d t)) ∪
        (pre d {d t}).filter (· < t) := by
    ext u
    simp only [mem_filter, mem_union, Prod.Lex.toLex_lt_toLex, mem_pre]
    constructor
    · rintro ⟨hu, h | ⟨h, h'⟩⟩
      · exact Or.inl ⟨hu, rk_lt_rk hu.2 (Fin.lt_def.2 h)⟩
      · refine Or.inr ⟨⟨hu.1, ?_⟩, h'⟩
        rw [Fin.ext h]
        simpa using (mem_erase.1 hdt).1
    · rintro (⟨hu, h⟩ | ⟨⟨hu0, hu⟩, h'⟩)
      · exact ⟨hu, Or.inl (Fin.lt_def.1 ((rk_lt_rk_iff hu.2).1 h))⟩
      · have hdu : d u = d t := by simpa using (mem_erase.1 hu).2
        exact ⟨⟨hu0, hdu ▸ hdt⟩, Or.inr ⟨by rw [hdu], h'⟩⟩
  rw [hsplit, card_union_of_disjoint, ← sum_card_filter_orderEmbOfFin (pre d S) (S.erase 0) d
    (fun u hu => (mem_pre.1 hu).2)]
  · congr 1
    refine sum_congr rfl fun a _ => ?_
    congr 1
    ext u
    have ha := orderEmbOfFin_mem (S.erase 0) rfl a
    simp only [mem_filter, mem_pre]
    constructor
    · rintro ⟨⟨hu0, -⟩, h⟩
      exact ⟨hu0, by rw [h]; simpa using (mem_erase.1 ha).1⟩
    · rintro ⟨hu0, h⟩
      have h' : d u = (S.erase 0).orderEmbOfFin rfl a := by simpa using (mem_erase.1 h).2
      exact ⟨⟨hu0, h' ▸ ha⟩, h'⟩
  · rw [disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_pre] at hu hu'
    have hdu : d u = d t := by simpa using (mem_erase.1 hu'.1.2).2
    rw [hdu] at hu
    exact lt_irrefl _ hu.2

end Shuffle

/-! ### The cocycle identity -/

section Cocycle

variable {m n p : ℕ}

lemma pre_erase (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    pre d (S.erase 0) = pre d S := by
  ext t
  simp

lemma zero_notMem_pre (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    (0 : Fin (m + 1)) ∉ pre d S := by
  simp

lemma erase_pre (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    (pre d S).erase 0 = pre d S :=
  erase_eq_of_notMem (zero_notMem_pre d S)

lemma filter_pre_eq (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    {x : Fin (n + 1)} (hx : x ∈ S.erase 0) : (pre d S).filter (fun v => d v = x) = pre d {x} := by
  ext v
  simp only [mem_filter, mem_pre]
  constructor
  · rintro ⟨⟨hv, -⟩, h⟩
    exact ⟨hv, by rw [h]; simpa using (mem_erase.1 hx).1⟩
  · rintro ⟨hv, h⟩
    have h' : d v = x := by simpa using (mem_erase.1 h).2
    exact ⟨⟨hv, h' ▸ hx⟩, h'⟩

/-- A sum over the positions of `Y` is a sum over `Y`. -/
lemma sum_filter_orderEmbOfFin {α M : Type*} [LinearOrder α] [AddCommMonoid M] (Y : Finset α)
    (P : α → Prop) [DecidablePred P] (F : α → M) :
    ∑ b ∈ univ.filter (fun b : Fin Y.card => P (Y.orderEmbOfFin rfl b)),
        F (Y.orderEmbOfFin rfl b) = ∑ y ∈ Y.filter P, F y := by
  have hY : univ.map (Y.orderEmbOfFin rfl).toEmbedding = Y := by
    ext y
    simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨b, rfl⟩; exact orderEmbOfFin_mem Y rfl b
    · intro hy; exact ⟨rkFin Y hy, orderEmbOfFin_rkFin Y hy⟩
  conv_rhs => rw [← hY]
  rw [filter_map, sum_map]
  rfl

/-- The sizes of the fibres over a set `Y ∌ 0` add up to `|d^*Y ∖ 0|`. -/
lemma card_pre_eq_sum_of_zero_notMem (d : Fin (m + 1) → Fin (n + 1)) {Y : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ Y) :
    (pre d Y).card = ∑ b : Fin Y.card, (pre d {Y.orderEmbOfFin rfl b}).card := by
  have hY : Y.erase 0 = Y := erase_eq_of_notMem h0
  have hm : ∀ u ∈ pre d Y, d u ∈ Y := fun u hu => mem_of_mem_erase (mem_pre.1 hu).2
  have h := sum_card_filter_orderEmbOfFin (pre d Y) Y d hm Y.card
  rw [filter_true_of_mem fun b _ => b.2,
    filter_true_of_mem fun u hu => rk_lt_card (hm u hu)] at h
  rw [← h]
  refine sum_congr rfl fun b _ => ?_
  have hb : Y.orderEmbOfFin rfl b ∈ Y.erase 0 := hY.symm ▸ orderEmbOfFin_mem Y rfl b
  rw [filter_pre_eq d Y hb]

/-- The sizes of the fibres over `S ∖ 0` add up to `|d^*S ∖ 0|`. -/
lemma card_pre_eq_sum (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    (pre d S).card =
      ∑ a : Fin (S.erase 0).card, (pre d {(S.erase 0).orderEmbOfFin rfl a}).card := by
  rw [← card_pre_eq_sum_of_zero_notMem d (notMem_erase 0 S), pre_erase]

/-- The elements over the first `rk x` fibres. -/
lemma card_filter_lt_eq_sum (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    {x : Fin (n + 1)} (hx : x ∈ S.erase 0) :
    ((pre d S).filter fun v => d v < x).card =
      ∑ a ∈ univ.filter (fun a : Fin (S.erase 0).card => (a : ℕ) < rk (S.erase 0) x),
        (pre d {(S.erase 0).orderEmbOfFin rfl a}).card := by
  rw [sum_congr rfl fun a _ => (congrArg card
    (filter_pre_eq d S (orderEmbOfFin_mem (S.erase 0) rfl a))).symm,
    sum_card_filter_orderEmbOfFin (pre d S) (S.erase 0) d (fun u hu => (mem_pre.1 hu).2)]
  congr 1
  refine filter_congr fun v hv => (rk_lt_rk_iff (mem_pre.1 hv).2).symm

/-- **Counting form of `σ_d(S)`**: `σ_d(S)(t)` counts the elements over earlier fibres, then
the elements of the fibre of `t` before `t`. -/
theorem val_fibreSort_rkFin' (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    {t : Fin (m + 1)} (ht : t ∈ pre d S) :
    (fibreSort d S (rkFin _ ht) : ℕ) =
      ((pre d S).filter fun v => d v < d t).card + rk (pre d {d t}) t := by
  rw [val_fibreSort_rkFin, card_filter_lt_eq_sum d S (mem_pre.1 ht).2]

lemma fibreSort_lt_fibreSort_iff (d : Fin (m + 1) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (i j : Fin (pre d S).card) :
    fibreSort d S i < fibreSort d S j ↔
      toLex ((d ((pre d S).orderEmbOfFin rfl i) : ℕ), (pre d S).orderEmbOfFin rfl i) <
        toLex ((d ((pre d S).orderEmbOfFin rfl j) : ℕ), (pre d S).orderEmbOfFin rfl j) := by
  rw [fibreSort_eq_sort, sort_symm_lt_sort_symm_iff, toLex_lt_toLex_orderEmb]

lemma lex_split {α γ : Type*} [LinearOrder α] [DecidableEq γ] (X : Finset γ) (g : γ → ℕ) (h : γ → α) (y : ℕ)
    (u : α) : (X.filter fun v => toLex (g v, h v) < toLex (y, u)) =
      (X.filter fun v => g v < y) ∪ (X.filter fun v => g v = y ∧ h v < u) := by
  ext v
  simp only [mem_filter, mem_union, Prod.Lex.toLex_lt_toLex]
  tauto

lemma lex_split_disjoint {α γ : Type*} [LinearOrder α] (X : Finset γ) (g : γ → ℕ) (h : γ → α)
    (y : ℕ) (u : α) :
    Disjoint (X.filter fun v => g v < y) (X.filter fun v => g v = y ∧ h v < u) := by
  rw [disjoint_left]
  intro v hv hv'
  simp only [mem_filter] at hv hv'
  omega

lemma card_filter_lt_eq_sum_of_zero_notMem (d : Fin (m + 1) → Fin (n + 1))
    {Y : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ Y) {x : Fin (n + 1)} :
    ((pre d Y).filter fun v => d v < x).card =
      ∑ b ∈ univ.filter (fun b : Fin Y.card => (b : ℕ) < rk Y x),
        (pre d {Y.orderEmbOfFin rfl b}).card := by
  have hY : Y.erase 0 = Y := erase_eq_of_notMem h0
  have hm : ∀ u ∈ pre d Y, d u ∈ Y := fun u hu => mem_of_mem_erase (mem_pre.1 hu).2
  rw [sum_congr rfl fun b _ => (congrArg card
    (filter_pre_eq d Y (hY.symm ▸ orderEmbOfFin_mem Y rfl b))).symm,
    sum_card_filter_orderEmbOfFin (pre d Y) Y d hm]
  congr 1
  exact filter_congr fun v hv => (rk_lt_rk_iff (hm v hv)).symm

lemma eq_finSigmaFinEquiv_of_val {k : ℕ} {n : Fin k → ℕ} (x : Fin (∑ a, n a)) (a : Fin k)
    (y : ℕ) (hy : y < n a) (h : (x : ℕ) = ∑ b ∈ univ.filter (· < a), n b + y) :
    x = finSigmaFinEquiv (⟨a, ⟨y, hy⟩⟩ : Σ a, Fin (n a)) :=
  Fin.ext (by rw [h, Equiv.Perm.val_finSigmaFinEquiv])

/-- The block sizes of the inflation in the cocycle: the `d`-fibres over `c^*S ∖ 0`. -/
abbrev inflSize (d : Fin (m + 1) → Fin (n + 1)) (T : Finset (Fin (n + 1))) (b : Fin T.card) : ℕ :=
  (pre d {T.orderEmbOfFin rfl b}).card

/-- The block sizes of the block sum in the cocycle: `|(c ∘ d)⁻¹(s)|`, `s ∈ S ∖ 0`. -/
abbrev sumSize (d : Fin (m + 1) → Fin (n + 1)) (c : Fin (n + 1) → Fin (p + 1))
    (S : Finset (Fin (p + 1))) (a : Fin (S.erase 0).card) : ℕ :=
  (pre d (pre c {(S.erase 0).orderEmbOfFin rfl a})).card

lemma sum_inflSize (d : Fin (m + 1) → Fin (n + 1)) (c : Fin (n + 1) → Fin (p + 1)) (hc : c 0 = 0)
    (S : Finset (Fin (p + 1))) : ∑ b, inflSize d (pre c S) b = (pre (c ∘ d) S).card := by
  rw [pre_comp d hc, card_pre_eq_sum_of_zero_notMem d (zero_notMem_pre c S)]

lemma sum_sumSize (d : Fin (m + 1) → Fin (n + 1)) (c : Fin (n + 1) → Fin (p + 1)) (hc : c 0 = 0)
    (S : Finset (Fin (p + 1))) : ∑ a, sumSize d c S a = (pre (c ∘ d) S).card := by
  rw [card_pre_eq_sum (c ∘ d) S]
  exact sum_congr rfl fun a _ => by rw [sumSize, pre_comp d hc]

/-- The offset of the image block under the inflation `σ_c(S)^[d]`: the `d`-fibres over the
points of `c^*S` before `u` in the order of `(c u, u)`. -/
lemma sum_inflSize_offset (d : Fin (m + 1) → Fin (n + 1)) (c : Fin (n + 1) → Fin (p + 1))
    (S : Finset (Fin (p + 1))) {u : Fin (n + 1)} (hu : u ∈ pre c S) :
    ∑ b ∈ univ.filter (· < fibreSort c S (rkFin _ hu)),
        inflSize d (pre c S) ((fibreSort c S).symm b) =
      ((pre d (pre c S)).filter fun w =>
        toLex ((c (d w) : ℕ), d w) < toLex ((c u : ℕ), u)).card := by
  have h1 : ∑ b ∈ univ.filter (· < fibreSort c S (rkFin _ hu)),
        inflSize d (pre c S) ((fibreSort c S).symm b) =
      ∑ b ∈ univ.filter (fun b => fibreSort c S b < fibreSort c S (rkFin _ hu)),
        inflSize d (pre c S) b := by
    refine sum_equiv (fibreSort c S).symm (fun b => ?_) (fun b _ => rfl)
    simp
  have h2 : (univ.filter fun b => fibreSort c S b < fibreSort c S (rkFin _ hu)) =
      univ.filter fun b => toLex ((c ((pre c S).orderEmbOfFin rfl b) : ℕ),
        (pre c S).orderEmbOfFin rfl b) < toLex ((c u : ℕ), u) := by
    refine filter_congr fun b _ => ?_
    rw [fibreSort_lt_fibreSort_iff, orderEmbOfFin_rkFin]
  rw [h1, h2, sum_filter_orderEmbOfFin (pre c S)
    (fun v => toLex ((c v : ℕ), v) < toLex ((c u : ℕ), u)) (fun v => (pre d {v}).card)]
  rw [card_eq_sum_card_fiberwise (f := d) (t := (pre c S).filter fun v =>
    toLex ((c v : ℕ), v) < toLex ((c u : ℕ), u))]
  · refine sum_congr rfl fun v hv => ?_
    have hvT : v ∈ (pre c S).erase 0 := by
      rw [erase_pre]; exact (mem_filter.1 hv).1
    rw [← filter_pre_eq d (pre c S) hvT, filter_filter]
    congr 1
    have hPv := (mem_filter.1 hv).2
    refine filter_congr fun w _ => ?_
    constructor
    · intro h
      first | exact h.2 | exact ⟨by rw [h]; exact hPv, h⟩ | exact ⟨h, by rw [h]; exact hPv⟩
    · intro h
      first | exact h.2 | exact ⟨by rw [h]; exact hPv, h⟩ | exact ⟨h, by rw [h]; exact hPv⟩
  · intro w hw
    simp only [coe_filter, Set.mem_setOf_eq] at hw ⊢
    exact ⟨mem_of_mem_erase (mem_pre.1 hw.1).2, hw.2⟩

/-- **The cocycle identity** (Theorem 7 of *May's construction in matrix form*): for pointed
maps `d : m → n`, `c : n → p` and `S ⊆ p`,
`σ_{c∘d}(S) = (⊕_{s ∈ S ∖ 0} σ_d(c^*{0, s}))⁻¹ * σ_c(S)^[d] * σ_d(c^*S)`,
the block sum taken in the order `s₁ < ⋯ < s_r`, the inflation along the `d`-fibres over
`c^*S ∖ 0`, and the three permutations transported to `Fin |(c ∘ d)^*S ∖ 0|`. In matrix form,
with diagrammatic products, `P_{c∘d}(S) = P_d(c^*S) · P_c(S)^[d] · (⊕ P_d(c^*{0, s}))ᵀ`. -/
theorem fibreSort_comp (d : Fin (m + 1) → Fin (n + 1)) {c : Fin (n + 1) → Fin (p + 1)}
    (hc : c 0 = 0) (S : Finset (Fin (p + 1))) :
    fibreSort (c ∘ d) S =
      ((finCongr (sum_sumSize d c hc S)).permCongr
          (Equiv.Perm.blockSum (sumSize d c S)
            fun a => fibreSort d (pre c {(S.erase 0).orderEmbOfFin rfl a})))⁻¹ *
        (finCongr (sum_inflSize d c hc S)).permCongr
          (Equiv.Perm.inflate (fibreSort c S) (inflSize d (pre c S))) *
        (finCongr (congrArg card (pre_comp d hc S)).symm).permCongr (fibreSort d (pre c S)) := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine Equiv.ext fun i => ?_
  obtain ⟨t, ht, rfl⟩ : ∃ t, ∃ ht : t ∈ pre (c ∘ d) S, rkFin _ ht = i :=
    ⟨_, orderEmbOfFin_mem _ rfl i, rkFin_orderEmbOfFin _ i⟩
  have ht' : t ∈ pre d (pre c S) := pre_comp d hc S ▸ ht
  have hs : c (d t) ∈ S.erase 0 := (mem_pre.1 ht).2
  have hu : d t ∈ pre c S := (mem_pre.1 ht').2 |> mem_of_mem_erase
  have hdt0 : d t ≠ 0 := fun h => by rw [h, hc] at hs; simp at hs
  -- the left-hand side, in block form for the block sum
  set a := rkFin (S.erase 0) hs
  have ha : (S.erase 0).orderEmbOfFin rfl a = c (d t) := orderEmbOfFin_rkFin _ hs
  have htB : t ∈ pre d (pre c {(S.erase 0).orderEmbOfFin rfl a}) := by
    rw [ha, ← pre_comp d hc]
    exact mem_pre.2 ⟨(mem_pre.1 ht).1, mem_erase.2 ⟨(mem_erase.1 hs).1, mem_singleton_self _⟩⟩
  have hL : Fin.cast (sum_sumSize d c hc S).symm (fibreSort (c ∘ d) S (rkFin _ ht)) =
      finSigmaFinEquiv (⟨a, rkFin _ htB⟩ : Σ a, Fin (sumSize d c S a)) := by
    refine eq_finSigmaFinEquiv_of_val _ a _ (rkFin _ htB).2 ?_
    rw [Fin.val_cast, val_fibreSort_rkFin]
    congr 1
    · exact sum_congr rfl fun a' _ => by rw [sumSize, pre_comp d hc]
    · simp only [rkFin, Function.comp_apply]
      rw [ha, ← pre_comp d hc]
  -- the right-hand side, in block form for the inflation
  set b := rkFin (pre c S) hu
  have htI : t ∈ pre d {(pre c S).orderEmbOfFin rfl b} := by
    rw [orderEmbOfFin_rkFin]; simp [(mem_pre.1 ht).1, hdt0]
  have hR : Fin.cast (congrArg card (pre_comp d hc S)) (rkFin _ ht) = rkFin _ ht' :=
    Fin.ext (by show rk (pre (c ∘ d) S) t = rk (pre d (pre c S)) t; rw [pre_comp d hc])
  have hD : Fin.cast (sum_inflSize d c hc S).symm
      (Fin.cast (congrArg card (pre_comp d hc S)).symm
        (fibreSort d (pre c S) (rkFin _ ht'))) =
      finSigmaFinEquiv (⟨b, rkFin _ htI⟩ : Σ b, Fin (inflSize d (pre c S) b)) := by
    refine eq_finSigmaFinEquiv_of_val _ b _ (rkFin _ htI).2 ?_
    rw [Fin.val_cast, Fin.val_cast, val_fibreSort_rkFin',
      card_filter_lt_eq_sum_of_zero_notMem d (zero_notMem_pre c S)]
    refine congrArg₂ (· + ·) (sum_congr (filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl) ?_
    show rk (pre d {d t}) t = rk (pre d {(pre c S).orderEmbOfFin rfl b}) t
    rw [orderEmbOfFin_rkFin]
  apply Fin.ext
  simp only [Perm.mul_apply, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  rw [hR, hL, hD, Perm.blockSum_apply, Perm.val_inflate, Perm.val_finSigmaFinEquiv,
    val_fibreSort_rkFin', sum_inflSize_offset d c S hu]
  have hI : ((rkFin _ htI : Fin _) : ℕ) = rk (pre d {d t}) t := by
    show rk (pre d {(pre c S).orderEmbOfFin rfl b}) t = _
    rw [orderEmbOfFin_rkFin]
  have hX : ((pre d (pre c S)).filter fun w => (c (d w) : ℕ) < c (d t)).card =
      ∑ a' ∈ univ.filter (· < a), sumSize d c S a' := by
    rw [← pre_comp d hc]
    refine Eq.trans ?_ ((card_filter_lt_eq_sum (c ∘ d) S hs).trans
      (sum_congr (filter_congr fun _ _ => Iff.rfl) fun a' _ => by rw [sumSize, pre_comp d hc]))
    congr 1
  have hY : ((pre d (pre c S)).filter fun w => (c (d w) : ℕ) = c (d t) ∧ d w < d t).card =
      ((pre d (pre c {(S.erase 0).orderEmbOfFin rfl a})).filter fun v => d v < d t).card := by
    rw [ha, ← pre_comp d hc, ← pre_comp d hc]
    congr 1
    ext w
    simp only [mem_filter, mem_pre, mem_erase, mem_singleton, Function.comp_apply, Fin.val_inj]
    constructor
    · rintro ⟨⟨hw0, hne, -⟩, heq, hlt⟩
      exact ⟨⟨hw0, hne, heq⟩, hlt⟩
    · rintro ⟨⟨hw0, hne, heq⟩, hlt⟩
      exact ⟨⟨hw0, hne, heq ▸ (mem_erase.1 hs).2⟩, heq, hlt⟩
  rw [lex_split, card_union_of_disjoint (lex_split_disjoint _ _ _ _ _), hX, hY, hI]
  dsimp only
  omega

end Cocycle

end StableAdams.GammaSpaceHomotopyTheory.FinPt

/-! ### The graded rigid image -/

namespace StableAdams.GammaSpaceHomotopyTheory

section RigidImage

variable {A B C : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The graded rigid image `d_I(U) = {b₀} ∪ {b ∈ d(U) : b ≠ b₀, d⁻¹(b) ⊆ U ∪ I₀}` of Definition 3.9,
`I₀` the zero set of the grade `I`. -/
def rigidImage (d : A → B) (b₀ : B) (I : A → ℕ) (U : Finset A) : Finset B :=
  insert b₀ ((U.image d).filter fun b => b ≠ b₀ ∧ ∀ a, d a = b → a ∈ U ∨ I a = 0)

variable {d : A → B} {b₀ : B} {I : A → ℕ} {U V : Finset A}

lemma mem_rigidImage {b : B} :
    b ∈ rigidImage d b₀ I U ↔
      b = b₀ ∨ (b ≠ b₀ ∧ (∃ a ∈ U, d a = b) ∧ ∀ a, d a = b → a ∈ U ∨ I a = 0) := by
  simp only [rigidImage, mem_insert, mem_filter, mem_image]
  tauto

lemma base_mem_rigidImage : b₀ ∈ rigidImage d b₀ I U := mem_insert_self _ _

lemma rigidImage_mono (h : U ⊆ V) : rigidImage d b₀ I U ⊆ rigidImage d b₀ I V := by
  intro b hb
  rw [mem_rigidImage] at hb ⊢
  rcases hb with hb | ⟨hb, ⟨a, ha, rfl⟩, hall⟩
  · exact Or.inl hb
  · exact Or.inr ⟨hb, ⟨a, h ha, rfl⟩, fun a' ha' => (hall a' ha').imp_left (@h a')⟩

variable {a₀ : A}

lemma rigidImage_base (hd : d a₀ = b₀) : rigidImage d b₀ I {a₀} = {b₀} := by
  ext b
  rw [mem_rigidImage, mem_singleton]
  constructor
  · rintro (h | ⟨hb, ⟨a, ha, rfl⟩, -⟩)
    · exact h
    · rw [mem_singleton] at ha; subst ha; exact absurd hd hb
  · exact Or.inl

lemma rigidImage_id (hU : a₀ ∈ U) : rigidImage id a₀ I U = U := by
  ext b
  rw [mem_rigidImage]
  constructor
  · rintro (rfl | ⟨-, ⟨a, ha, rfl⟩, -⟩)
    · exact hU
    · exact ha
  · intro hb
    by_cases hb0 : b = a₀
    · exact Or.inl hb0
    · exact Or.inr ⟨hb0, ⟨b, hb, rfl⟩, fun a ha => Or.inl (by rw [← ha] at hb; exact hb)⟩

/-- **Lemma 3.10, strict composition**: `(c ∘ d)_I = c_J ∘ d_I` for any grade `J` on `B` whose
zero set away from `b₀` is `J₀ = {b : d⁻¹(b) ⊆ I₀}`, e.g. `J = d(I)` (`rigidImage_comp`); only `c`
must be pointed. -/
lemma rigidImage_comp_of_zero_iff [Fintype B] {c₀ : C} (c : B → C) (hc : c b₀ = c₀) (J : B → ℕ)
    (hJ : ∀ b, b ≠ b₀ → (J b = 0 ↔ ∀ a, d a = b → I a = 0)) (U : Finset A) :
    rigidImage (c ∘ d) c₀ I U = rigidImage c c₀ J (rigidImage d b₀ I U) := by
  ext u
  rw [mem_rigidImage, mem_rigidImage]
  by_cases hu : u = c₀
  · simp [hu]
  simp only [hu, false_or, ne_eq, not_false_eq_true, true_and, Function.comp_apply]
  constructor
  · -- `(⊆)`: some `t ∈ U` has `c (d t) = u`, and every `t'` over `u` lies in `U ∪ I₀`
    rintro ⟨⟨t, htU, rfl⟩, hall⟩
    have hd : ∀ s, c s = c (d t) → s ≠ b₀ := fun s hs h => hu (by rw [← hs, h, hc])
    refine ⟨⟨d t, mem_rigidImage.2 (Or.inr ⟨hd _ rfl, ⟨t, htU, rfl⟩,
      fun t' ht' => hall t' (by rw [ht'])⟩), rfl⟩, fun s hs => ?_⟩
    by_cases hex : ∃ t' ∈ U, d t' = s
    · exact Or.inl (mem_rigidImage.2 (Or.inr ⟨hd s hs, hex,
        fun t' ht' => hall t' (by rw [ht', hs])⟩))
    · refine Or.inr ((hJ s (hd s hs)).2 fun t' ht' => ?_)
      exact (hall t' (by rw [ht', hs])).resolve_left fun h => hex ⟨t', h, ht'⟩
  · -- `(⊇)`: some `s ∈ d_I(U)` has `c s = u`; a `t'` over `u` lies over `d_I(U)` or over `J₀`
    rintro ⟨⟨s, hs, rfl⟩, hall⟩
    have hs0 : s ≠ b₀ := by rintro rfl; exact hu hc
    obtain ⟨t, htU, rfl⟩ := ((mem_rigidImage.1 hs).resolve_left hs0).2.1
    refine ⟨⟨t, htU, rfl⟩, fun t' ht' => ?_⟩
    have hd' : d t' ≠ b₀ := fun h => hu (by rw [← ht', h, hc])
    rcases hall (d t') ht' with h | h
    · exact ((mem_rigidImage.1 h).resolve_left hd').2.2 t' rfl
    · exact Or.inr ((hJ _ hd').1 h t' rfl)

/-- The pushed-forward grade `d(I)`, `d(I)_b = ∑_{d a = b} I a` (Example 2.2). -/
def gradePush (d : A → B) (I : A → ℕ) (b : B) : ℕ := ∑ a ∈ univ.filter (fun a => d a = b), I a

lemma gradePush_eq_zero_iff {b : B} : gradePush d I b = 0 ↔ ∀ a, d a = b → I a = 0 := by
  rw [gradePush, sum_eq_zero_iff]
  simp

/-- **Lemma 3.10**: `(c ∘ d)_I = c_{d(I)} ∘ d_I`. -/
lemma rigidImage_comp [Fintype B] {c₀ : C} (c : B → C) (hc : c b₀ = c₀) (U : Finset A) :
    rigidImage (c ∘ d) c₀ I U = rigidImage c c₀ (gradePush d I) (rigidImage d b₀ I U) :=
  rigidImage_comp_of_zero_iff c hc (gradePush d I) (fun _ _ => gradePush_eq_zero_iff) U

end RigidImage

end StableAdams.GammaSpaceHomotopyTheory

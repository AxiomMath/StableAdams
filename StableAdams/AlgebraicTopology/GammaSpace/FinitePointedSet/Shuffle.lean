module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Block permutations and the graded rigid image

Block permutations of `Fin (∑ a, n a)`, whose `a`-th block is the interval of
`finSigmaFinEquiv ⟨a, ·⟩`, and the graded rigid image of May's construction:

* `Equiv.Perm.inflate Q n`: the permutation `Q` of `k` blocks inflated to whole blocks of sizes `n`
  (`Q^[n]`), sending the `i`-th element of block `a` to the `i`-th element of block `Q a`;
* `Equiv.Perm.blockSum n τ`: the block sum `τ₀ ⊕ ⋯ ⊕ τ_{k-1}`, acting inside each block, and its
  two-block case `Equiv.Perm.blockSum₂`;
* `rigidImage d b₀ I U`: the graded rigid image `d_I(U)` of a pointed map, and its strict
  composition `(c ∘ d)_I = c_J ∘ d_I` (`rigidImage_comp_of_zero_iff`).
-/

open Finset

namespace Equiv.Perm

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
def blockSum₂ {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) : Perm (Fin (i + j)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

@[simp] lemma blockSum₂_castAdd {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (r : Fin i) :
    blockSum₂ σ τ (Fin.castAdd j r) = Fin.castAdd j (σ r) := by
  simp [blockSum₂, Equiv.permCongr_apply]

@[simp] lemma blockSum₂_natAdd {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (r : Fin j) :
    blockSum₂ σ τ (Fin.natAdd i r) = Fin.natAdd i (τ r) := by
  simp [blockSum₂, Equiv.permCongr_apply]

lemma val_blockSum₂ {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (x : Fin (i + j)) :
    (blockSum₂ σ τ x : ℕ) =
      if h : (x : ℕ) < i then (σ ⟨x, h⟩ : ℕ) else i + τ ⟨x - i, by omega⟩ := by
  induction x using Fin.addCases with
  | left a => simp [a.2]
  | right b => simp

end Equiv.Perm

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
zero set away from `b₀` is `J₀ = {b : d⁻¹(b) ⊆ I₀}`, e.g. `J = d(I)`; only `c`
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

end RigidImage

end StableAdams.GammaSpaceHomotopyTheory

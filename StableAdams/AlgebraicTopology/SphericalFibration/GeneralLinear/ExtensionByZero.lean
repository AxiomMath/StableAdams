module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Continuity
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uniform values of complex vectors and matrices

To state the strict permutative identities of the general-linear graded category without
transporting along `Fin (i + j) = Fin (j + i)`, vectors `v : Fin i → ℂ` and matrices
`A : Matrix (Fin i) (Fin i) ℂ` are extended by zero to `ℕ → ℂ` and `ℕ → ℕ → ℂ` (`vext`, `mext`,
both injective for fixed `i`).  Concatenation, block sums, products, identities and the block
transposition become the uniform operations `cat`, `blk`, `mmV`, `idV`, `sigV`, and the
identities used later are proved on these values.
-/

noncomputable section

open Finset

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Extension by zero -/

/-- Extension of a vector by zero. -/
def vext {i : ℕ} (v : Fin i → ℂ) : ℕ → ℂ := fun k => if h : k < i then v ⟨k, h⟩ else 0

/-- Extension of a matrix by zero. -/
def mext {i : ℕ} (A : Matrix (Fin i) (Fin i) ℂ) : ℕ → ℕ → ℂ :=
  fun k l => if h : k < i ∧ l < i then A ⟨k, h.1⟩ ⟨l, h.2⟩ else 0

theorem vext_injective (i : ℕ) : Function.Injective (vext (i := i)) := by
  intro v w h
  funext k
  have := congrFun h k
  simpa [vext, k.2] using this

theorem mext_injective (i : ℕ) : Function.Injective (mext (i := i)) := by
  intro A B h
  funext k l
  have := congrFun (congrFun h k) l
  simpa [mext, k.2, l.2] using this

/-- Supported in `[0, i)`. -/
def VSupp (i : ℕ) (u : ℕ → ℂ) : Prop := ∀ k, i ≤ k → u k = 0

/-- Supported in `[0, i)²`. -/
def MSupp (i : ℕ) (A : ℕ → ℕ → ℂ) : Prop := ∀ k l, (i ≤ k ∨ i ≤ l) → A k l = 0

theorem vext_supp {i : ℕ} (v : Fin i → ℂ) : VSupp i (vext v) := fun k hk => by
  simp [vext, not_lt.2 hk]

theorem mext_supp {i : ℕ} (A : Matrix (Fin i) (Fin i) ℂ) : MSupp i (mext A) := fun k l h => by
  have : ¬ (k < i ∧ l < i) := by omega
  simp [mext, this]

/-! ### Uniform operations -/

/-- Concatenation after `i` coordinates. -/
def cat (i : ℕ) (v w : ℕ → ℂ) : ℕ → ℂ := fun k => if k < i then v k else w (k - i)

/-- Block sum after `i` coordinates. -/
def blk (i : ℕ) (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun k l =>
  if k < i then (if l < i then A k l else 0) else (if l < i then 0 else B (k - i) (l - i))

/-- Product of matrices of size `N`. -/
def mmV (N : ℕ) (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun k l => ∑ m ∈ range N, A k m * B m l

/-- Matrix times vector, size `N`. -/
def mvV (N : ℕ) (A : ℕ → ℕ → ℂ) (u : ℕ → ℂ) : ℕ → ℂ := fun k => ∑ m ∈ range N, A k m * u m

/-- The identity of size `N`. -/
def idV (N : ℕ) : ℕ → ℕ → ℂ := fun k l => if k = l ∧ k < N then 1 else 0

/-- The block transposition of `[0, i + j)`: `l ↦ l + i` for `l < j`, `l ↦ l - j` otherwise. -/
def flipN (i j l : ℕ) : ℕ := if l < j then l + i else l - j

/-- The permutation matrix of `flipN`. -/
def sigV (i j : ℕ) : ℕ → ℕ → ℂ := fun k l => if k < i + j ∧ l < i + j ∧ k = flipN i j l then 1 else 0

/-! ### Extension formulas -/

theorem vext_append {i j : ℕ} (v : Fin i → ℂ) (w : Fin j → ℂ) :
    vext (Fin.append v w) = cat i (vext v) (vext w) := by
  funext k
  simp only [vext, cat]
  by_cases hk : k < i
  · have hk' : k < i + j := by omega
    simp only [hk', hk, dite_true, ite_true]
    exact Fin.append_left v w ⟨k, hk⟩
  · simp only [hk, ite_false]
    by_cases hk2 : k < i + j
    · have hk3 : k - i < j := by omega
      simp only [hk2, hk3, dite_true]
      have : (⟨k, hk2⟩ : Fin (i + j)) = Fin.natAdd i ⟨k - i, hk3⟩ := Fin.ext (by simp; omega)
      rw [this]
      exact Fin.append_right v w _
    · have hk3 : ¬ k - i < j := by omega
      simp only [hk2, hk3, dite_false]

theorem vext_mulVec {i : ℕ} (A : Matrix (Fin i) (Fin i) ℂ) (v : Fin i → ℂ) :
    vext (A.mulVec v) = mvV i (mext A) (vext v) := by
  funext k
  simp only [mvV]
  by_cases hk : k < i
  · have e1 : vext (A.mulVec v) k = ∑ m : Fin i, A ⟨k, hk⟩ m * v m := by
      simp [vext, hk, Matrix.mulVec, dotProduct]
    rw [e1, ← Fin.sum_univ_eq_sum_range (fun m => mext A k m * vext v m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mext, vext, hk, m.2]
  · have e1 : vext (A.mulVec v) k = 0 := by simp [vext, hk]
    rw [e1]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    simp [mext, hk]

theorem mext_mul {i : ℕ} (A B : Matrix (Fin i) (Fin i) ℂ) :
    mext (A * B) = mmV i (mext A) (mext B) := by
  funext k l
  simp only [mmV]
  by_cases h : k < i ∧ l < i
  · have e1 : mext (A * B) k l = ∑ m : Fin i, A ⟨k, h.1⟩ m * B m ⟨l, h.2⟩ := by
      simp [mext, h.1, h.2, Matrix.mul_apply]
    rw [e1, ← Fin.sum_univ_eq_sum_range (fun m => mext A k m * mext B m l)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mext, h.1, h.2, m.2]
  · have e1 : mext (A * B) k l = 0 := by simp only [mext, h, dite_false]
    rw [e1]
    refine (Finset.sum_eq_zero fun m hm => ?_).symm
    by_cases hk : k < i
    · have hl : ¬ l < i := fun hl => h ⟨hk, hl⟩
      simp [mext, hl]
    · simp [mext, hk]

theorem mext_one (i : ℕ) : mext (1 : Matrix (Fin i) (Fin i) ℂ) = idV i := by
  funext k l
  simp only [mext, idV]
  by_cases h : k < i ∧ l < i
  · rw [dite_eq_left h, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl; simp [h.1]
    · have : (⟨k, h.1⟩ : Fin i) ≠ ⟨l, h.2⟩ := fun e => hkl (congrArg Fin.val e)
      simp [this, hkl]
  · rw [dite_eq_right h]
    have : ¬ (k = l ∧ k < i) := by
      rintro ⟨rfl, hk⟩; exact h ⟨hk, hk⟩
    rw [ite_eq_right this]

/-! ### Concatenation and block sums -/

theorem cat_assoc (i j : ℕ) (u v w : ℕ → ℂ) : cat (i + j) (cat i u v) w = cat i u (cat j v w) := by
  funext k
  simp only [cat]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem cat_zero_left (u v : ℕ → ℂ) : cat 0 u v = v := by
  funext k; simp [cat]

theorem cat_zero_right {i : ℕ} {u : ℕ → ℂ} (hu : VSupp i u) (z : ℕ → ℂ) (hz : ∀ k, z k = 0) :
    cat i u z = u := by
  funext k
  simp only [cat]
  split_ifs with hk
  · rfl
  · rw [hz, hu k (by omega)]

theorem blk_assoc (i j : ℕ) (A B C : ℕ → ℕ → ℂ) :
    blk (i + j) (blk i A B) C = blk i A (blk j B C) := by
  funext k l
  simp only [blk]
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

theorem blk_zero_left (A B : ℕ → ℕ → ℂ) : blk 0 A B = B := by
  funext k l; simp [blk]

theorem blk_zero_right {i : ℕ} {A : ℕ → ℕ → ℂ} (hA : MSupp i A) (Z : ℕ → ℕ → ℂ)
    (hZ : ∀ k l, Z k l = 0) : blk i A Z = A := by
  funext k l
  simp only [blk]
  split_ifs <;> first | rfl | (rw [hZ]; exact (hA _ _ (by omega)).symm) |
    exact (hA _ _ (by omega)).symm

theorem idV_zero : ∀ k l, idV 0 k l = 0 := fun k l => by simp [idV]

/-! ### Permutation matrices on values -/

/-- The permutation matrix of `f` on `[0, N)`: entry `(p, q)` is `1` iff `p = f q`. -/
def permV (N : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℂ := fun p q => if p < N ∧ q < N ∧ p = f q then 1 else 0

theorem permV_congr {N : ℕ} {f g : ℕ → ℕ} (h : ∀ q, q < N → f q = g q) : permV N f = permV N g := by
  funext p q
  simp only [permV]
  by_cases hq : q < N
  · rw [h q hq]
  · simp [hq]

theorem idV_eq_permV (N : ℕ) : idV N = permV N id := by
  funext p q
  simp only [idV, permV, id]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

theorem sigV_eq_permV (i j : ℕ) : sigV i j = permV (i + j) (flipN i j) := rfl

theorem permV_supp (N : ℕ) (f : ℕ → ℕ) : MSupp N (permV N f) := fun p q h => by
  simp only [permV]
  rw [ite_eq_right]
  omega

/-- Row sums against a permutation matrix. -/
theorem sum_mul_permV {N : ℕ} {f : ℕ → ℕ} (hf : ∀ q, q < N → f q < N) (F : ℕ → ℂ) (q : ℕ) :
    ∑ m ∈ range N, F m * permV N f m q = if q < N then F (f q) else 0 := by
  simp only [permV]
  by_cases hq : q < N
  · rw [ite_eq_left hq]
    rw [Finset.sum_eq_single (f q)]
    · simp [hq, hf q hq]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.2 (hf q hq)) h
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [hq]

/-- Column sums against a permutation matrix, with inverse `g`. -/
theorem sum_permV_mul {N : ℕ} {f g : ℕ → ℕ} (hg : ∀ p, p < N → g p < N)
    (hfg : ∀ p, p < N → f (g p) = p) (hgf : ∀ q, q < N → g (f q) = q) (F : ℕ → ℂ) (p : ℕ) :
    ∑ m ∈ range N, permV N f p m * F m = if p < N then F (g p) else 0 := by
  simp only [permV]
  by_cases hp : p < N
  · rw [ite_eq_left hp]
    rw [Finset.sum_eq_single (g p)]
    · simp [hp, hg p hp, hfg p hp]
    · intro m hm hne
      have hm' := Finset.mem_range.1 hm
      have : ¬ (p = f m) := fun e => hne (by rw [e, hgf m hm'])
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (hg p hp)) h
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [hp]

theorem permV_mul_permV {N : ℕ} {f g : ℕ → ℕ} (hf : ∀ q, q < N → f q < N)
    (hg : ∀ q, q < N → g q < N) : mmV N (permV N f) (permV N g) = permV N (f ∘ g) := by
  funext p q
  simp only [mmV]
  rw [sum_mul_permV hg]
  simp only [permV, Function.comp]
  by_cases hq : q < N
  · simp [hq, hg q hq]
  · simp [hq]

/-- `f ⊕ g` on `[0, i + j)`. -/
def blkMap (i : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ := fun q => if q < i then f q else g (q - i) + i

theorem blk_permV {i j : ℕ} {f g : ℕ → ℕ} (hf : ∀ q, q < i → f q < i) (hg : ∀ q, q < j → g q < j) :
    blk i (permV i f) (permV j g) = permV (i + j) (blkMap i f g) := by
  funext p q
  simp only [blk, permV, blkMap]
  by_cases hp : p < i <;> by_cases hq : q < i
  · simp only [hp, hq, ite_true, true_and]
    by_cases h : p = f q
    · simp [h, show f q < i + j by have := hf q hq; omega, show q < i + j by omega]
    · simp [h]
  · simp only [hp, hq, ite_true, ite_false]
    rw [ite_eq_right]
    omega
  · simp only [hp, hq, ite_true, ite_false]
    rw [ite_eq_right]
    have := hf q hq
    omega
  · simp only [hp, hq, ite_false]
    by_cases hpq : p - i < j ∧ q - i < j ∧ p - i = g (q - i)
    · rw [ite_eq_left hpq, ite_eq_left ⟨by omega, by omega, by omega⟩]
    · rw [ite_eq_right hpq, ite_eq_right]
      intro h
      have := hg (q - i)
      exact hpq ⟨by omega, by omega, by omega⟩

theorem flipN_lt {i j l : ℕ} (h : l < i + j) : flipN i j l < i + j := by
  unfold flipN; split_ifs <;> omega

theorem flipN_lt' {i j l : ℕ} (h : l < j + i) : flipN j i l < i + j := by
  unfold flipN; split_ifs <;> omega

theorem flipN_flipN {i j l : ℕ} (h : l < i + j) : flipN j i (flipN i j l) = l := by
  unfold flipN; split_ifs <;> omega

/-- **Naturality of the block transposition**: `(A ⊕ B) σ = σ (B ⊕ A)`. -/
theorem blk_mul_sigV {i j : ℕ} {A B : ℕ → ℕ → ℂ} (hA : MSupp i A) (hB : MSupp j B) :
    mmV (i + j) (blk i A B) (sigV i j) = mmV (i + j) (sigV i j) (blk j B A) := by
  funext k l
  simp only [mmV, sigV_eq_permV]
  rw [sum_mul_permV (fun q hq => flipN_lt hq), sum_permV_mul (g := flipN j i)
    (fun p hp => flipN_lt' (by omega)) (fun p hp => by
      have := @flipN_flipN j i p (by omega); exact this)
    (fun q hq => flipN_flipN hq)]
  simp only [blk, flipN]
  split_ifs <;> first | rfl | omega | (exact hA _ _ (by omega)) | (exact hB _ _ (by omega)) |
    (exact (hA _ _ (by omega)).symm) | (exact (hB _ _ (by omega)).symm) | (congr 1 <;> omega)

/-- **The symmetry squares to the identity**: `σ_{i,j} σ_{j,i} = 1`. -/
theorem sigV_mul_sigV (i j : ℕ) : mmV (i + j) (sigV i j) (sigV j i) = idV (i + j) := by
  rw [sigV_eq_permV, show sigV j i = permV (i + j) (flipN j i) from by
      rw [sigV_eq_permV, Nat.add_comm],
    permV_mul_permV (fun q hq => flipN_lt hq) (fun q hq => flipN_lt' (by omega)), idV_eq_permV]
  refine permV_congr fun q hq => ?_
  simp only [Function.comp, id]
  have := @flipN_flipN j i q (by omega)
  exact this

theorem sigV_zero_left (j : ℕ) : sigV 0 j = idV j := by
  rw [sigV_eq_permV, idV_eq_permV, Nat.zero_add]
  exact permV_congr fun q hq => by simp [flipN, hq]

theorem sigV_zero_right (i : ℕ) : sigV i 0 = idV i := by
  rw [sigV_eq_permV, idV_eq_permV, Nat.add_zero]
  exact permV_congr fun q hq => by simp [flipN]

/-- **The hexagon**: `σ_{i+j,k} = (1_i ⊕ σ_{j,k}) (σ_{i,k} ⊕ 1_j)`. -/
theorem sigV_hexagon (i j k : ℕ) :
    sigV (i + j) k = mmV (i + (j + k)) (blk i (idV i) (sigV j k)) (blk (i + k) (sigV i k) (idV j)) := by
  rw [sigV_eq_permV, sigV_eq_permV, sigV_eq_permV, idV_eq_permV, idV_eq_permV,
    blk_permV (f := id) (fun q hq => hq) (fun q hq => flipN_lt hq),
    blk_permV (g := id) (fun q hq => flipN_lt hq) (fun q hq => hq),
    show i + k + j = i + (j + k) by omega, permV_mul_permV]
  · rw [show i + j + k = i + (j + k) by omega]
    refine permV_congr fun q hq => ?_
    simp only [Function.comp, blkMap, flipN, id]
    split_ifs <;> omega
  · intro q hq; simp only [blkMap, flipN, id]; split_ifs <;> omega
  · intro q hq; simp only [blkMap, flipN, id]; split_ifs <;> omega

end StableAdams.ConnectiveComplexKTheory.Graded

module

public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The equally spaced coordinate grid on the cube (`finite-cubical-grid-cover-subcomplexes`, part 1)

Fix `N ≥ 1`. A coordinate cell is `a : Fin (2N+1)`: even `a = 2j` is the grid point `j/N`, odd
`a = 2j+1` the grid interval `[j/N, (j+1)/N]` (`piece`). Every `t ∈ I` has a **carrier**
`carrier1 t`, the smallest piece containing it (`mem_piece_iff`). A cell of `I^r` is a tuple of
coordinate cells, its closed box is the product of the pieces, and a point lies in a box iff its
carrier is a face of the cell (`mem_box_iff`). For a face-closed set `F` of cells, `realSet F`, the
union of its closed boxes, is a closed subset of the cube (`isClosed_realSet`); such sets are closed
under unions and intersections (`realSet_union`, `realSet_inter`).
-/

noncomputable section

open scoped unitInterval Topology
open Set

namespace StableAdams.SimplicialSpaceRealization.Grid

variable (N : ℕ)

/-- Coordinate cells. -/
abbrev C1 := Fin (2 * N + 1)

/-- Lower endpoint. -/
def lo (a : C1 N) : ℝ := (((a : ℕ) / 2 : ℕ) : ℝ) / N

/-- Upper endpoint. -/
def hi (a : C1 N) : ℝ := ((((a : ℕ) + 1) / 2 : ℕ) : ℝ) / N

/-- The closed piece of a coordinate cell. -/
def piece (a : C1 N) : Set I := {t | lo N a ≤ t ∧ (t : ℝ) ≤ hi N a}

variable {N}

theorem isClosed_piece (a : C1 N) : IsClosed (piece N a) :=
  (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

variable (hN : 0 < N)
include hN

theorem floor_le_N (t : I) : ⌊(N : ℝ) * t⌋₊ ≤ N := by
  apply Nat.floor_le_of_le
  have := t.2.2
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- The carrier of `t`: the smallest piece containing `t`. -/
def carrier1 (t : I) : C1 N :=
  if hne : (⌊(N : ℝ) * t⌋₊ : ℝ) = (N : ℝ) * t then
    ⟨2 * ⌊(N : ℝ) * t⌋₊, by have := floor_le_N hN t; omega⟩
  else ⟨2 * ⌊(N : ℝ) * t⌋₊ + 1, by
    have h1 := floor_le_N hN t
    rcases lt_or_eq_of_le h1 with h | h
    · omega
    · exfalso
      apply hne
      have h2 : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ (N : ℝ) * t :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2.1)
      have h3 : (N : ℝ) * t ≤ N := by
        have := t.2.2; have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith
      rw [h] at h2 ⊢
      linarith⟩

theorem Npos : (0 : ℝ) < N := by exact_mod_cast hN

theorem lo_even (j : ℕ) (h : 2 * j < 2 * N + 1) : lo N ⟨2 * j, h⟩ = j / N := by
  simp only [lo]; congr 2; omega

theorem hi_even (j : ℕ) (h : 2 * j < 2 * N + 1) : hi N ⟨2 * j, h⟩ = j / N := by
  simp only [hi]; congr 2; omega

theorem lo_odd (j : ℕ) (h : 2 * j + 1 < 2 * N + 1) : lo N ⟨2 * j + 1, h⟩ = j / N := by
  simp only [lo]; congr 2; omega

theorem hi_odd (j : ℕ) (h : 2 * j + 1 < 2 * N + 1) : hi N ⟨2 * j + 1, h⟩ = (j + 1) / N := by
  simp only [hi]
  rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]
  push_cast; ring

theorem mem_piece_carrier1 (t : I) : t ∈ piece N (carrier1 hN t) := by
  have hNp := Npos hN
  have h2 : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2.1)
  have h3 : (N : ℝ) * t < ⌊(N : ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
  unfold carrier1
  split_ifs with h
  · simp only [piece, mem_ofPred_eq]
    rw [lo_even hN, hi_even hN, h]
    field_simp
    exact ⟨le_refl _, le_refl _⟩
  · simp only [piece, mem_ofPred_eq]
    rw [lo_odd hN, hi_odd hN, div_le_iff₀ hNp, le_div_iff₀ hNp]
    constructor <;> linarith

/-- A grid point is a value `j / N`. -/
def IsGridPt (t : I) : Prop := ∃ j : ℕ, (t : ℝ) = j / N

theorem carrier1_even_iff (t : I) :
    (carrier1 hN t : ℕ) % 2 = 0 ↔ IsGridPt (N := N) t := by
  have hNp := Npos hN
  unfold carrier1 IsGridPt
  split_ifs with h
  · simp only [Nat.mul_mod_right, true_iff]
    exact ⟨_, by rw [h]; field_simp⟩
  · simp only [Fin.val_mk, show (2 * ⌊(N : ℝ) * t⌋₊ + 1) % 2 = 1 by omega, one_ne_zero, false_iff,
      not_exists]
    intro j hj
    apply h
    rw [hj, mul_div_cancel₀ _ hNp.ne', Nat.floor_natCast]

/-- **Carriers**: `t` lies in a piece iff the piece contains the carrier piece of `t`. -/
theorem mem_piece_iff (t : I) (b : C1 N) : t ∈ piece N b ↔ piece N (carrier1 hN t) ⊆ piece N b := by
  have hNp := Npos hN
  refine ⟨fun hb => ?_, fun h => h (mem_piece_carrier1 hN t)⟩
  have h2 : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2.1)
  have h3 : (N : ℝ) * t < ⌊(N : ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
  unfold carrier1
  split_ifs with h
  · intro s hs
    simp only [piece, mem_ofPred_eq, lo_even hN, hi_even hN] at hs
    have : s = t := by
      apply Subtype.ext
      have : (s : ℝ) = ⌊(N : ℝ) * t⌋₊ / N := le_antisymm hs.2 hs.1
      rw [this, h]; field_simp
    rw [this]; exact hb
  · -- `t` is interior to its grid interval, hence `b` is that interval
    obtain ⟨b, hbN⟩ := b
    simp only [piece, mem_ofPred_eq, lo, hi] at hb
    have hlo : ((b / 2 : ℕ) : ℝ) ≤ (N : ℝ) * t := by
      have := hb.1; rw [div_le_iff₀ hNp] at this; linarith
    have hhi : (N : ℝ) * t ≤ (((b + 1) / 2 : ℕ) : ℝ) := by
      have := hb.2; rw [le_div_iff₀ hNp] at this; linarith
    have hne : (N : ℝ) * t ≠ ⌊(N : ℝ) * t⌋₊ := fun e => h e.symm
    have hflo : ⌊(N : ℝ) * t⌋₊ = b / 2 := by
      have hle : b / 2 ≤ ⌊(N : ℝ) * t⌋₊ := Nat.le_floor hlo
      by_contra hc
      have hlt : b / 2 < ⌊(N : ℝ) * t⌋₊ := lt_of_le_of_ne hle (Ne.symm hc)
      have : (b + 1) / 2 ≤ ⌊(N : ℝ) * t⌋₊ := by omega
      have : (((b + 1) / 2 : ℕ) : ℝ) ≤ ⌊(N : ℝ) * t⌋₊ := by exact_mod_cast this
      have : (N : ℝ) * t ≤ ⌊(N : ℝ) * t⌋₊ := le_trans hhi this
      exact hne (le_antisymm this h2)
    have hodd : b % 2 = 1 := by
      by_contra hev
      have : (b + 1) / 2 = b / 2 := by omega
      rw [this, ← hflo] at hhi
      exact hne (le_antisymm hhi h2)
    have hb' : b = 2 * ⌊(N : ℝ) * t⌋₊ + 1 := by omega
    subst hb'
    exact fun _ hs => hs

theorem lo_le_hi (a : C1 N) : lo N a ≤ hi N a := by
  simp only [lo, hi]
  gcongr
  omega

theorem lo_nonneg (a : C1 N) : 0 ≤ lo N a := by simp only [lo]; positivity

theorem hi_le_one (a : C1 N) : hi N a ≤ 1 := by
  have hNp := Npos hN
  simp only [hi]
  rw [div_le_one hNp]
  have : ((a : ℕ) + 1) / 2 ≤ N := by omega
  exact_mod_cast this

/-- The lower endpoint as a point of `I`. -/
def loI (a : C1 N) : I := ⟨lo N a, lo_nonneg hN a, (lo_le_hi hN a).trans (hi_le_one hN a)⟩

/-- The upper endpoint as a point of `I`. -/
def hiI (a : C1 N) : I := ⟨hi N a, (lo_nonneg hN a).trans (lo_le_hi hN a), hi_le_one hN a⟩

theorem piece_inj {a b : C1 N} (h : piece N a = piece N b) : a = b := by
  have hNp := Npos hN
  have hla : loI hN a ∈ piece N b := by rw [← h]; exact ⟨le_refl _, lo_le_hi hN a⟩
  have hha : hiI hN a ∈ piece N b := by rw [← h]; exact ⟨lo_le_hi hN a, le_refl _⟩
  have hlb : loI hN b ∈ piece N a := by rw [h]; exact ⟨le_refl _, lo_le_hi hN b⟩
  have hhb : hiI hN b ∈ piece N a := by rw [h]; exact ⟨lo_le_hi hN b, le_refl _⟩
  have h1 : lo N a = lo N b := le_antisymm hlb.1 hla.1
  have h2 : hi N a = hi N b := le_antisymm hha.2 hhb.2
  simp only [lo, hi] at h1 h2
  rw [div_left_inj' hNp.ne', Nat.cast_inj] at h1 h2
  exact Fin.ext (by omega)

end StableAdams.SimplicialSpaceRealization.Grid

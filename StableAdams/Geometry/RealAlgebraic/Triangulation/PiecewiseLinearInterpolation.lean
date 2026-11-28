module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

@[expose] public section

/-!
# Piecewise-linear interpolation through finitely many points

`plInterp X V r y` interpolates linearly through the points `(X j, V j)`, `j < r`, at `y`
(within `[X 0, X (r-1)]`). For strictly increasing `X`:

* `plInterp_eq_of_mem`: on `[X j, X (j+1)]` it is the affine interpolation of the two endpoints;
* `plInterp_eq_node`: at a node `X j` it is `V j`;
* `plInterp_strictMonoOn`: for strictly increasing `V` it is strictly increasing on the range.
-/

noncomputable section

open Set

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- Affine interpolation between `(a, u)` and `(b, v)` at `y`. -/
def lerp (a b u v y : ℝ) : ℝ := u + (y - a) / (b - a) * (v - u)

lemma lerp_left (a b u v : ℝ) : lerp a b u v a = u := by simp [lerp]

lemma lerp_right {a b : ℝ} (h : a < b) (u v : ℝ) : lerp a b u v b = v := by
  have : b - a ≠ 0 := (sub_pos.2 h).ne'
  simp only [lerp, div_self this, one_mul]; ring

/-- Piecewise-linear interpolation through `(X j, V j)`, `j < r`. -/
def plInterp (X V : ℕ → ℝ) (r : ℕ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ j, j + 1 < r ∧ X j ≤ y ∧ y ≤ X (j + 1) then
      lerp (X h.choose) (X (h.choose + 1)) (V h.choose) (V (h.choose + 1)) y
    else if h' : ∃ j, j < r ∧ X j = y then V h'.choose else 0

variable {X V : ℕ → ℝ} {r : ℕ}

/-- Interpolation on the `j`-th interval. -/
theorem plInterp_eq_of_mem (hX : ∀ i j, i < j → j < r → X i < X j) {j : ℕ} (hj : j + 1 < r)
    {y : ℝ} (hy : X j ≤ y ∧ y ≤ X (j + 1)) :
    plInterp X V r y = lerp (X j) (X (j + 1)) (V j) (V (j + 1)) y := by
  classical
  have hex : ∃ j, j + 1 < r ∧ X j ≤ y ∧ y ≤ X (j + 1) := ⟨j, hj, hy⟩
  simp only [plInterp, dite_eq_left hex]
  set k := hex.choose
  obtain ⟨hk, hky1, hky2⟩ := hex.choose_spec
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · -- `y` is the common node `X (k+1) = X j`
    have h1 : X (k + 1) ≤ X j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with he | hl
      · rw [show k + 1 = j from he]
      · exact (hX _ _ hl (by omega)).le
    have hy1 : y = X (k + 1) := le_antisymm hky2 (h1.trans hy.1)
    have hy2 : y = X j := le_antisymm (hky2.trans h1) hy.1
    rw [hy1, lerp_right (hX _ _ (Nat.lt_succ_self k) hk)]
    rw [← hy1, hy2, lerp_left]
    have : k + 1 = j := by
      by_contra hne
      have := hX (k + 1) j (lt_of_le_of_ne (Nat.succ_le_of_lt hlt) hne) (by omega)
      rw [← hy1, ← hy2] at this; exact lt_irrefl _ this
    rw [this]
  · rfl
  · have h1 : X (j + 1) ≤ X k := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with he | hl
      · rw [show j + 1 = k from he]
      · exact (hX _ _ hl (by omega)).le
    have hy1 : y = X k := le_antisymm (hy.2.trans h1) hky1
    have hy2 : y = X (j + 1) := le_antisymm hy.2 (h1.trans hky1)
    rw [hy1, lerp_left, ← hy1, hy2, lerp_right (hX _ _ (Nat.lt_succ_self j) hj)]
    have : j + 1 = k := by
      by_contra hne
      have := hX (j + 1) k (lt_of_le_of_ne (Nat.succ_le_of_lt hgt) hne) (by omega)
      rw [← hy1, ← hy2] at this; exact lt_irrefl _ this
    rw [this]

/-- Interpolation at a node. -/
theorem plInterp_eq_node (hX : ∀ i j, i < j → j < r → X i < X j) {j : ℕ} (hj : j < r) :
    plInterp X V r (X j) = V j := by
  classical
  by_cases hjr : j + 1 < r
  · rw [plInterp_eq_of_mem hX hjr ⟨le_rfl, (hX _ _ (Nat.lt_succ_self j) hjr).le⟩, lerp_left]
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · -- `r = 1`, `j = 0`
      subst h0
      have hr : r = 1 := by omega
      have hne : ¬ ∃ i, i + 1 < r ∧ X i ≤ X 0 ∧ X 0 ≤ X (i + 1) := by
        rintro ⟨i, hi, -⟩; omega
      simp only [plInterp, dite_eq_right hne]
      have hex : ∃ i, i < r ∧ X i = X 0 := ⟨0, hj, rfl⟩
      rw [dite_eq_left hex]
      obtain ⟨hi, -⟩ := hex.choose_spec
      have : hex.choose = 0 := by omega
      rw [this]
    · have hj' : j - 1 + 1 < r := by omega
      have := plInterp_eq_of_mem (V := V) hX hj' (y := X j)
        ⟨(hX _ _ (by omega) hj).le, by rw [Nat.sub_add_cancel hpos]⟩
      rw [this, Nat.sub_add_cancel hpos, lerp_right (hX _ _ (by omega) hj)]

lemma lerp_strictMono {a b u v : ℝ} (hab : a < b) (huv : u < v) : StrictMono (lerp a b u v) := by
  intro y y' h
  simp only [lerp]
  have : (y - a) / (b - a) < (y' - a) / (b - a) := div_lt_div_of_pos_right (by linarith) (by linarith)
  nlinarith

lemma lerp_mem {a b u v y : ℝ} (hab : a < b) (huv : u ≤ v) (hy : a ≤ y ∧ y ≤ b) :
    u ≤ lerp a b u v y ∧ lerp a b u v y ≤ v := by
  simp only [lerp]
  have h0 : 0 ≤ (y - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h1 : (y - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  constructor <;> nlinarith

/-- Every point of the node range lies in some interval. -/
lemma exists_interval (hX : ∀ i j, i < j → j < r → X i < X j) (hr : 2 ≤ r) {y : ℝ}
    (hy : X 0 ≤ y ∧ y ≤ X (r - 1)) : ∃ j, j + 1 < r ∧ X j ≤ y ∧ y ≤ X (j + 1) := by
  classical
  have hex : ∃ j, y ≤ X (j + 1) ∧ j + 1 < r := ⟨r - 2, by rw [show r - 2 + 1 = r - 1 by omega]; exact hy.2, by omega⟩
  set j := Nat.find hex
  obtain ⟨hj1, hj2⟩ := Nat.find_spec hex
  refine ⟨j, hj2, ?_, hj1⟩
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0]; exact hy.1
  · have hmin : ¬ (y ≤ X (j - 1 + 1) ∧ j - 1 + 1 < r) := Nat.find_min hex (by omega)
    rw [show j - 1 + 1 = j by omega] at hmin
    exact le_of_lt (lt_of_not_ge fun h => hmin ⟨h, by omega⟩)

/-- **Strict monotonicity of piecewise-linear interpolation.** -/
theorem plInterp_strictMonoOn (hX : ∀ i j, i < j → j < r → X i < X j)
    (hV : ∀ i j, i < j → j < r → V i < V j) :
    StrictMonoOn (plInterp X V r) (Icc (X 0) (X (r - 1))) := by
  intro y hy y' hy' hlt
  rcases lt_or_ge r 2 with hr | hr
  · -- at most one node: the range is a point
    have : X (r - 1) ≤ X 0 := by
      rcases Nat.lt_or_ge (r - 1) 1 with h | h
      · rw [show r - 1 = 0 by omega]
      · omega
    linarith [hy.1, hy'.2]
  obtain ⟨j, hj, hj1, hj2⟩ := exists_interval hX hr hy
  obtain ⟨j', hj', hj1', hj2'⟩ := exists_interval hX hr hy'
  have hXj : X j < X (j + 1) := hX _ _ (Nat.lt_succ_self j) hj
  have hXj' : X j' < X (j' + 1) := hX _ _ (Nat.lt_succ_self j') hj'
  rw [plInterp_eq_of_mem hX hj ⟨hj1, hj2⟩, plInterp_eq_of_mem hX hj' ⟨hj1', hj2'⟩]
  rcases lt_trichotomy j j' with hjj | rfl | hjj
  · have hV1 := hV _ _ (Nat.lt_succ_self j) hj
    have hV1' := hV _ _ (Nat.lt_succ_self j') hj'
    have m1 := lerp_mem (u := V j) (v := V (j + 1)) hXj hV1.le ⟨hj1, hj2⟩
    have m2 := lerp_mem (u := V j') (v := V (j' + 1)) hXj' hV1'.le ⟨hj1', hj2'⟩
    have hVle : V (j + 1) ≤ V j' := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjj) with he | hl
      · rw [show j + 1 = j' from he]
      · exact (hV _ _ hl (by omega)).le
    rcases lt_or_eq_of_le hj2 with hy1 | hy1
    · have := lerp_strictMono (u := V j) (v := V (j + 1)) hXj hV1 hy1
      rw [lerp_right hXj] at this
      linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjj) with he | hl
      · have he' : j + 1 = j' := he
        have hgt : X j' < y' := by rw [← he', ← hy1]; exact hlt
        have := lerp_strictMono (u := V j') (v := V (j' + 1)) hXj' hV1' hgt
        rw [lerp_left] at this
        linarith
      · have := hV _ _ hl (by omega)
        linarith
  · exact lerp_strictMono hXj (hV _ _ (Nat.lt_succ_self j) hj) hlt
  · exfalso
    have : X (j' + 1) ≤ X j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjj) with he | hl
      · rw [show j' + 1 = j from he]
      · exact (hX _ _ hl (by omega)).le
    linarith

end StableAdams.ConnectiveComplexKTheory.SingularLocal

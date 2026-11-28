module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# The prism retraction `Δⁿ × I → Δⁿ × 0 ∪ ∂Δⁿ × I`

An explicit continuous retraction of the prism onto its "open box", by radial projection from the
point `(b, 2)` above the barycenter `b`, written with the barycentric gauge
`g(x) = 1 - (n + 1) min xᵢ` (so `g = 1` exactly on `∂Δⁿ` and `g(b) = 0`):

* if `g x ≤ 1 - t/2`: `(x, t) ↦ (b + 2/(2 - t) (x - b), 0)`;
* otherwise: `(x, t) ↦ (b + (x - b)/g x, 2 - (2 - t)/g x)`.

This is the cell input for the homotopy extension property of realized monomorphisms.
-/

open Topology unitInterval

namespace StableAdams.GammaSpaceHomotopyTheory

namespace CellRetract

variable (n : ℕ)

/-- The minimal coordinate. -/
noncomputable def mn (x : Fin (n + 1) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

/-- The barycentric gauge. -/
noncomputable def gauge (x : Fin (n + 1) → ℝ) : ℝ := 1 - (n + 1) * mn n x

/-- `b + c (x - b)`. -/
noncomputable def bc (c : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => (1 - c) / (n + 1) + c * x i

lemma continuous_mn : Continuous (mn n) := by
  unfold mn
  exact Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

lemma continuous_gauge : Continuous (gauge n) :=
  continuous_const.sub (continuous_const.mul (continuous_mn n))

lemma mn_le (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : mn n x ≤ x i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_mn (x : Fin (n + 1) → ℝ) : ∃ i, x i = mn n x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

variable {n}

/-- The domain `Δⁿ × I`. -/
abbrev D := stdSimplex ℝ (Fin (n + 1)) × I

lemma mn_nonneg {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) : 0 ≤ mn n x := by
  obtain ⟨i, hi⟩ := exists_mn n x
  rw [← hi]
  exact hx.1 i

lemma gauge_le_one {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) :
    gauge n x ≤ 1 := by
  have := mn_nonneg hx
  unfold gauge
  have : (0 : ℝ) ≤ (n + 1) * mn n x := by positivity
  linarith

lemma gauge_eq_one {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1))) {i : Fin (n + 1)}
    (hi : x i = 0) : gauge n x = 1 := by
  have h1 := mn_nonneg hx
  have h2 := mn_le n x i
  rw [hi] at h2
  have : mn n x = 0 := le_antisymm h2 h1
  unfold gauge
  rw [this]
  ring

lemma sum_bc (c : ℝ) {x : Fin (n + 1) → ℝ} (hx : ∑ i, x i = 1) : ∑ i, bc n c x i = 1 := by
  unfold bc
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma bc_ge (c : ℝ) (hc : 0 ≤ c) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (1 - c * gauge n x) / (n + 1) ≤ bc n c x i := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hm := mul_le_mul_of_nonneg_left (mn_le n x i) (mul_nonneg hc hpos.le)
  unfold bc gauge
  rw [div_le_iff₀ hpos]
  have key : ((1 - c) / (n + 1) + c * x i) * (n + 1) = (1 - c) + c * (n + 1) * x i := by
    field_simp
  rw [key]
  nlinarith [hm]

lemma bc_mem (c : ℝ) (hc : 0 ≤ c) {x : Fin (n + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (n + 1)))
    (hcg : c * gauge n x ≤ 1) : bc n c x ∈ stdSimplex ℝ (Fin (n + 1)) := by
  refine ⟨fun i => le_trans ?_ (bc_ge c hc x i), sum_bc c hx.2⟩
  apply div_nonneg <;> [linarith; positivity]

lemma bc_eq_zero (x : Fin (n + 1) → ℝ) (hg : gauge n x ≠ 0) :
    ∃ i, bc n (1 / gauge n x) x i = 0 := by
  obtain ⟨i, hi⟩ := exists_mn n x
  refine ⟨i, ?_⟩
  unfold bc
  rw [hi]
  unfold gauge at hg ⊢
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma bc_one (x : Fin (n + 1) → ℝ) : bc n 1 x = x := by
  funext i
  simp [bc]

/-- The raw retraction formula on `Δⁿ × I`. -/
noncomputable def rawR (p : D (n := n)) : (Fin (n + 1) → ℝ) × ℝ :=
  if gauge n p.1.1 ≤ 1 - (p.2 : ℝ) / 2 then
    (bc n (2 / (2 - (p.2 : ℝ))) p.1.1, 0)
  else
    (bc n (1 / max (gauge n p.1.1) (1 / 2)) p.1.1,
      2 - (2 - (p.2 : ℝ)) / max (gauge n p.1.1) (1 / 2))

lemma two_sub_pos (p : D (n := n)) : 0 < 2 - (p.2 : ℝ) := by
  have := p.2.2.2
  linarith

lemma continuous_rawR : Continuous (rawR (n := n)) := by
  have hg : Continuous fun p : D (n := n) => gauge n p.1.1 :=
    (continuous_gauge n).comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun p : D (n := n) => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous fun p : D (n := n) => (p.1 : Fin (n + 1) → ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hbc : ∀ {c : D (n := n) → ℝ}, Continuous c →
      Continuous fun p : D (n := n) => bc n (c p) p.1.1 := by
    intro c hc
    refine continuous_pi fun i => ?_
    exact ((continuous_const.sub hc).div_const _).add (hc.mul ((continuous_apply i).comp hx))
  have hmax : Continuous fun p : D (n := n) => max (gauge n p.1.1) (1 / 2 : ℝ) :=
    hg.max continuous_const
  have hmax0 : ∀ p : D (n := n), max (gauge n p.1.1) (1 / 2 : ℝ) ≠ 0 := fun p =>
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  refine Continuous.if_le ?_ ?_ hg (continuous_const.sub (ht.div_const _)) ?_
  · exact (hbc (continuous_const.div (continuous_const.sub ht) fun p => (two_sub_pos p).ne')).prodMk
      continuous_const
  · exact (hbc (continuous_const.div hmax hmax0)).prodMk
      (continuous_const.sub ((continuous_const.sub ht).div hmax hmax0))
  · intro p hp
    have h2 := two_sub_pos p
    have hm : max (gauge n p.1.1) (1 / 2 : ℝ) = gauge n p.1.1 := by
      apply max_eq_left
      rw [hp]
      have := p.2.2.2
      linarith
    rw [hm]
    have hg0 : gauge n p.1.1 ≠ 0 := by
      rw [hp]
      have := p.2.2.2
      linarith
    have e1 : 2 / (2 - (p.2 : ℝ)) = 1 / gauge n p.1.1 := by
      rw [hp]
      field_simp
      try ring
    have e2 : 2 - (2 - (p.2 : ℝ)) / gauge n p.1.1 = 0 := by
      rw [hp]
      field_simp
      try ring
    rw [e1, e2]

lemma rawR_mem (p : D (n := n)) :
    (rawR p).1 ∈ stdSimplex ℝ (Fin (n + 1)) ∧ (rawR p).2 ∈ I ∧
      ((rawR p).2 = 0 ∨ ∃ i, (rawR p).1 i = 0) := by
  have h2 := two_sub_pos p
  have hg1 := gauge_le_one p.1.2
  have ht0 := p.2.2.1
  have ht1 := p.2.2.2
  unfold rawR
  split_ifs with h
  · refine ⟨bc_mem _ (by positivity) p.1.2 ?_, ⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩
    rw [div_mul_eq_mul_div, div_le_one h2]
    linarith
  · push Not at h
    have hm : max (gauge n p.1.1) (1 / 2 : ℝ) = gauge n p.1.1 := by
      apply max_eq_left
      linarith
    have hgpos : 0 < gauge n p.1.1 := by linarith
    rw [hm]
    refine ⟨bc_mem _ (by positivity) p.1.2 (by rw [div_mul_cancel₀ _ hgpos.ne']), ⟨?_, ?_⟩,
      Or.inr (bc_eq_zero p.1.1 hgpos.ne')⟩
    · rw [sub_nonneg, div_le_iff₀ hgpos]
      linarith
    · have : 1 ≤ (2 - (p.2 : ℝ)) / gauge n p.1.1 := by
        rw [le_div_iff₀ hgpos]
        linarith
      linarith

/-- The prism retraction. -/
noncomputable def retr : C(D (n := n), D (n := n)) where
  toFun p := (⟨(rawR p).1, (rawR_mem p).1⟩, ⟨(rawR p).2, (rawR_mem p).2.1⟩)
  continuous_toFun := by
    have h := continuous_rawR (n := n)
    exact ((continuous_fst.comp h).subtype_mk _).prodMk ((continuous_snd.comp h).subtype_mk _)

/-- The open box `Δⁿ × 0 ∪ ∂Δⁿ × I`. -/
def box : Set (D (n := n)) := {p | (p.2 : ℝ) = 0 ∨ ∃ i, p.1.1 i = 0}

lemma retr_mem_box (p : D (n := n)) : retr p ∈ box := (rawR_mem p).2.2

lemma retr_of_mem_box {p : D (n := n)} (hp : p ∈ box) : retr p = p := by
  have hfst : ∀ q : D (n := n), (q.2 : ℝ) = 0 → rawR q = (q.1.1, (q.2 : ℝ)) := by
    intro q hq
    have hc : gauge n q.1.1 ≤ 1 - (q.2 : ℝ) / 2 := by
      rw [hq]
      simpa using gauge_le_one q.1.2
    unfold rawR
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hq]
    norm_num [bc_one]
  have key : rawR p = (p.1.1, (p.2 : ℝ)) := by
    rcases hp with h | ⟨i, hi⟩
    · exact hfst p h
    · by_cases ht : (p.2 : ℝ) = 0
      · exact hfst p ht
      · have hg := gauge_eq_one p.1.2 hi
        have htpos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm ht)
        have hc : ¬ gauge n p.1.1 ≤ 1 - (p.2 : ℝ) / 2 := by
          rw [hg]
          linarith
        unfold rawR
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc), hg]
        norm_num [bc_one]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst key)) (Subtype.ext (congrArg Prod.snd key))

end CellRetract

end StableAdams.GammaSpaceHomotopyTheory

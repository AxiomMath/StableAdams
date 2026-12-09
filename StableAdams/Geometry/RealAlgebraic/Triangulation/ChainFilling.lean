module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.BarycentricSubdivision
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Top-down filling of a chain

For a chain `D` of faces with nonnegative weights `w`, let `S b` be the weight strictly above `b`
and `fill λ b = max 0 (min (w b) (λ - S b))`: the weight of `b` filled when mass `λ` is poured in
from the top. Then:

* `sum_fill`: for `0 ≤ λ ≤ ∑ w`, the filled weights add up to `λ`;
* `fill_eq_of_lt`: below a partially or fully filled member everything above is full;
* `fill_mono`: filling is monotone in `λ`.
-/

noncomputable section

open Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace OSC

variable {L : OSC}

/-- Weight strictly above `b` in `D`. -/
def above (D : Finset L.Fc) (w : L.Fc → ℝ) (b : L.Fc) : ℝ :=
  ∑ b' ∈ D.filter (fun b' => b.1 ⊂ b'.1), w b'

/-- The filled weight of `b` at level `λ`. -/
def fill (D : Finset L.Fc) (w : L.Fc → ℝ) (lam : ℝ) (b : L.Fc) : ℝ :=
  max 0 (min (w b) (lam - above D w b))

lemma fill_nonneg (D : Finset L.Fc) (w : L.Fc → ℝ) (lam : ℝ) (b : L.Fc) : 0 ≤ fill D w lam b :=
  le_max_left _ _

lemma fill_le (D : Finset L.Fc) {w : L.Fc → ℝ} {b : L.Fc} (hw : 0 ≤ w b) (lam : ℝ) :
    fill D w lam b ≤ w b :=
  max_le hw (min_le_left _ _)

lemma fill_mono (D : Finset L.Fc) (w : L.Fc → ℝ) {lam lam' : ℝ} (h : lam ≤ lam') (b : L.Fc) :
    fill D w lam b ≤ fill D w lam' b :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma above_nonneg (D : Finset L.Fc) {w : L.Fc → ℝ} (hw : ∀ b, 0 ≤ w b) (b : L.Fc) :
    0 ≤ above D w b := Finset.sum_nonneg fun b' _ => hw b'

/-- In a chain, the weight above a lower member covers a higher member and what is above it. -/
lemma above_ge {D : Finset L.Fc} (hD : L.IsChain D) {w : L.Fc → ℝ} (hw : ∀ b, 0 ≤ w b)
    {b b' : L.Fc} (hb' : b' ∈ D) (hbb : b.1 ⊂ b'.1) : above D w b' + w b' ≤ above D w b := by
  classical
  simp only [above]
  have hsub : insert b' (D.filter fun x => b'.1 ⊂ x.1) ⊆ D.filter fun x => b.1 ⊂ x.1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨hb', hbb⟩
    · have := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨this.1, hbb.trans this.2⟩
  have hnot : b' ∉ D.filter fun x => b'.1 ⊂ x.1 := by
    simp [Finset.mem_filter]
  calc ∑ x ∈ D.filter (fun x => b'.1 ⊂ x.1), w x + w b'
      = ∑ x ∈ insert b' (D.filter fun x => b'.1 ⊂ x.1), w x := by
        rw [Finset.sum_insert hnot]; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x

/-- **Staircase property**: once a member is (partly) filled, everything above it is full. -/
lemma fill_eq_of_lt {D : Finset L.Fc} (hD : L.IsChain D) {w : L.Fc → ℝ} (hw : ∀ b, 0 ≤ w b)
    {lam : ℝ} {b b' : L.Fc} (hb' : b' ∈ D) (hbb : b.1 ⊂ b'.1) (hpos : 0 < fill D w lam b) :
    fill D w lam b' = w b' := by
  have h1 := above_ge hD hw hb' hbb
  have h2 : 0 < lam - above D w b := by
    by_contra h; push Not at h
    have : fill D w lam b = 0 := max_eq_left (le_trans (min_le_right _ _) h)
    linarith
  simp only [fill]
  rw [min_eq_left (by linarith), max_eq_right (hw b')]

/-- **Total filled mass.** -/
theorem sum_fill : ∀ (k : ℕ) (D : Finset L.Fc), D.card = k → L.IsChain D →
    ∀ {w : L.Fc → ℝ}, (∀ b, 0 ≤ w b) → ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ ∑ b ∈ D, w b →
      ∑ b ∈ D, fill D w lam b = lam
  | 0, D, hk, _, w, _, lam, h0, h1 => by
    rw [Finset.card_eq_zero] at hk; subst hk; simp only [Finset.sum_empty] at h1 ⊢; linarith
  | k + 1, D, hk, hD, w, hw, lam, h0, h1 => by
    classical
    have hne : D.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨τ, hτ, htop⟩ := L.chain_exists_top hne hD
    set D' := D.erase τ
    have hD' : L.IsChain D' := fun a ha b hb => hD a (Finset.mem_of_mem_erase ha) b
      (Finset.mem_of_mem_erase hb)
    have hcard : D'.card = k := by rw [Finset.card_erase_of_mem hτ]; omega
    -- the top has nothing above it
    have habove_top : above D w τ = 0 := by
      simp only [above]
      refine Finset.sum_eq_zero fun x hx => ?_
      have := Finset.mem_filter.1 hx
      exact absurd (htop x this.1) (not_subset_of_ssubset this.2)
    -- below the top, the weight above splits off the top
    have habove : ∀ b ∈ D', above D w b = w τ + above D' w b := by
      intro b hb
      simp only [above]
      have hbτ : b.1 ⊂ τ.1 := by
        have hb' := Finset.mem_erase.1 hb
        exact Finset.ssubset_iff_subset_ne.2 ⟨htop b hb'.2, fun h => hb'.1 (Subtype.ext h)⟩
      have : D.filter (fun x => b.1 ⊂ x.1) = insert τ (D'.filter fun x => b.1 ⊂ x.1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, D', Finset.mem_erase]
        constructor
        · rintro ⟨hx, hbx⟩
          by_cases hxτ : x = τ
          · exact Or.inl hxτ
          · exact Or.inr ⟨⟨hxτ, hx⟩, hbx⟩
        · rintro (rfl | ⟨⟨-, hx⟩, hbx⟩)
          · exact ⟨hτ, hbτ⟩
          · exact ⟨hx, hbx⟩
      rw [this, Finset.sum_insert (by simp [D'])]
    have hsum : ∑ b ∈ D, w b = w τ + ∑ b ∈ D', w b := (Finset.add_sum_erase D w hτ).symm
    rw [← Finset.add_sum_erase D _ hτ]
    have hfill_top : fill D w lam τ = min (w τ) lam := by
      simp only [fill, habove_top, sub_zero]
      exact max_eq_right (le_min (hw τ) h0)
    have hrest : ∀ b ∈ D', fill D w lam b = fill D' w (lam - w τ) b := by
      intro b hb
      simp only [fill, habove b hb]
      ring_nf
    rw [hfill_top, Finset.sum_congr rfl hrest]
    by_cases hle : lam ≤ w τ
    · rw [min_eq_right hle]
      have : ∀ b ∈ D', fill D' w (lam - w τ) b = 0 := fun b _ => by
        simp only [fill]
        exact max_eq_left (le_trans (min_le_right _ _) (by
          linarith [above_nonneg D' hw b]))
      rw [Finset.sum_eq_zero this, add_zero]
    · push Not at hle
      rw [min_eq_left hle.le, sum_fill k D' hcard hD' hw (by linarith) (by linarith)]
      ring

end OSC

end StableAdams.ConnectiveComplexKTheory.SingularLocal

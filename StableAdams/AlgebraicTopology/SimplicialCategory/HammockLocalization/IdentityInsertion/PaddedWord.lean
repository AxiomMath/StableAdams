module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ZigzagShape
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Padding words with two exterior negative letters


* `Bw w = - w -` and `Bf : Π ⥤ Π`, the functor adding a negative position at each end (a word
  map is extended by fixing the two end positions);
* `ins w : w ⟶ Bw w`, the inclusion of the original positions, natural in `w` (`ins_nat`);
* `hyb w : Bw w ⟶ Bw (Bw w)`, the hybrid of `ins (Bw w)` (at the left end) and `Bf.map (ins w)`
  (at the right end), natural in `w` (`hyb_nat`).
-/

open CategoryTheory

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

/-- **`- w -`**. -/
def Bw (w : SWord) : SWord :=
  ⟨w.n + 2, fun p => if h : 0 < p.val ∧ p.val ≤ w.n then w.s ⟨p.val - 1, by omega⟩ else false⟩

lemma Bw_s_mid (w : SWord) (p : Fin (Bw w).n) (h : 0 < p.val ∧ p.val ≤ w.n) :
    (Bw w).s p = w.s ⟨p.val - 1, by omega⟩ := dite_eq_left h

lemma Bw_s_end (w : SWord) (p : Fin (Bw w).n) (h : ¬ (0 < p.val ∧ p.val ≤ w.n)) :
    (Bw w).s p = false := dite_eq_right h

/-- The values of the extended position map. -/
def bv {a b : SWord} (f : Fin a.n → Fin b.n) (p : ℕ) : ℕ :=
  if h : 0 < p ∧ p ≤ a.n then (f ⟨p - 1, by omega⟩).val + 1 else if p = 0 then 0 else b.n + 1

lemma bv_lt {a b : SWord} (f : Fin a.n → Fin b.n) (p : ℕ) : bv f p < b.n + 2 := by
  unfold bv; split_ifs with h1 h2
  · have := (f ⟨p - 1, by omega⟩).isLt; omega
  · omega
  · omega

lemma bv_mid {a b : SWord} (f : Fin a.n → Fin b.n) (p : ℕ) (h : 0 < p ∧ p ≤ a.n) :
    bv f p = (f ⟨p - 1, by omega⟩).val + 1 := dite_eq_left h

lemma bv_zero {a b : SWord} (f : Fin a.n → Fin b.n) : bv f 0 = 0 := by simp [bv]

lemma bv_last {a b : SWord} (f : Fin a.n → Fin b.n) : bv f (a.n + 1) = b.n + 1 := by
  unfold bv; rw [dite_eq_right (by omega), ite_eq_right (by omega)]

/-- **`B` on word maps**: fix the two end positions. -/
def Bm {a b : SWordCat} (α : a ⟶ b) : (Bw a : SWordCat) ⟶ Bw b where
  f p := ⟨bv α.f p.val, bv_lt _ _⟩
  mono p q hpq := by
    have h : p.val ≤ q.val := hpq
    change bv α.f p.val ≤ bv α.f q.val
    have hp := p.isLt; have hq := q.isLt
    change p.val < a.n + 2 at hp; change q.val < a.n + 2 at hq
    unfold bv
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> try omega
    · have := α.mono (show (⟨p.val - 1, by omega⟩ : Fin a.n) ≤ ⟨q.val - 1, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
      exact Nat.succ_le_succ this
  sign p := by
    by_cases h : 0 < p.val ∧ p.val ≤ a.n
    · rw [Bw_s_mid a p h]
      have hb : 0 < bv α.f p.val ∧ bv α.f p.val ≤ b.n := by
        rw [bv_mid _ _ h]; have := (α.f ⟨p.val - 1, by omega⟩).isLt; omega
      rw [Bw_s_mid b _ hb, ← α.sign]
      congr 1; apply Fin.ext; simp only; rw [bv_mid _ _ h]; omega
    · rw [Bw_s_end a p h, Bw_s_end b]
      change ¬ (0 < bv α.f p.val ∧ bv α.f p.val ≤ b.n)
      unfold bv; rw [dite_eq_right h]; split_ifs <;> omega

lemma Bm_f {a b : SWordCat} (α : a ⟶ b) (p : Fin (Bw a).n) : ((Bm α).f p).val = bv α.f p.val :=
  rfl

/-- **The functor `B : Π ⥤ Π`**, `w ↦ - w -`. -/
def Bf : SWordCat ⥤ SWordCat where
  obj w := Bw w
  map α := Bm α
  map_id a := by
    apply SWord.Hom.ext; funext p; apply Fin.ext
    change bv id p.val = p.val
    have := p.isLt; change p.val < a.n + 2 at this
    unfold bv; split_ifs <;> simp_all <;> omega
  map_comp α β := by
    apply SWord.Hom.ext; funext p; apply Fin.ext
    change bv (β.f ∘ α.f) p.val = bv β.f (bv α.f p.val)
    have := p.isLt
    rename_i a b c
    change p.val < a.n + 2 at this
    by_cases h : 0 < p.val ∧ p.val ≤ a.n
    · rw [bv_mid _ _ h, bv_mid _ _ (by rw [bv_mid _ _ h]; have := (α.f ⟨p.val - 1, by omega⟩).isLt; omega)]
      simp only [Function.comp_apply]
      congr 3
      exact Fin.ext (by show _ = bv α.f p.val - 1; rw [bv_mid _ _ h]; omega)
    · by_cases h0 : p.val = 0
      · rw [h0, bv_zero, bv_zero, bv_zero]
      · have hl : p.val = a.n + 1 := by omega
        rw [hl, bv_last, bv_last, bv_last]

@[simp] lemma Bf_obj (w : SWordCat) : Bf.obj w = Bw w := rfl
@[simp] lemma Bf_map {a b : SWordCat} (α : a ⟶ b) : Bf.map α = Bm α := rfl

/-- The inclusion `w ⟶ - w -` of the original positions. -/
def ins (w : SWordCat) : w ⟶ (Bw w : SWordCat) where
  f p := ⟨p.val + 1, by change p.val + 1 < w.n + 2; omega⟩
  mono p q h := by change p.val + 1 ≤ q.val + 1; exact Nat.succ_le_succ h
  sign p := by
    rw [Bw_s_mid w _ (by simp only; omega)]; rfl

/-- **The inclusion is natural.** -/
lemma ins_nat {a b : SWordCat} (α : a ⟶ b) : α ≫ ins b = ins a ≫ Bm α := by
  apply SWord.Hom.ext; funext p; apply Fin.ext
  change (α.f p).val + 1 = bv α.f (p.val + 1)
  rw [bv_mid _ _ (by omega)]; rfl

/-- **The hybrid** `- w - ⟶ - - w - -`: the left end goes to position `1`, the right end to the
last position. -/
def hyb (w : SWordCat) : (Bw w : SWordCat) ⟶ Bw (Bw w) where
  f p := ⟨if p.val ≤ w.n then p.val + 1 else w.n + 3, by
    change _ < w.n + 2 + 2; split_ifs <;> omega⟩
  mono p q h := by
    have h : p.val ≤ q.val := h
    change (if p.val ≤ w.n then p.val + 1 else w.n + 3) ≤ (if q.val ≤ w.n then q.val + 1 else w.n + 3)
    have := q.isLt; change q.val < w.n + 2 at this
    split_ifs <;> omega
  sign p := by
    have hp := p.isLt; change p.val < w.n + 2 at hp
    have hBn : (Bw w).n = w.n + 2 := rfl
    by_cases h : 0 < p.val ∧ p.val ≤ w.n
    · rw [Bw_s_mid w p h]
      rw [Bw_s_mid (Bw w) _ (by simp only; split_ifs <;> omega)]
      rw [Bw_s_mid w _ (by simp only; split_ifs <;> omega)]
      congr 1; apply Fin.ext; simp only; split_ifs <;> omega
    · rw [Bw_s_end w p h]
      by_cases h0 : p.val = 0
      · rw [Bw_s_mid (Bw w) _ (by simp only; split_ifs <;> omega)]
        rw [Bw_s_end w]; simp only; split_ifs <;> omega
      · rw [Bw_s_end (Bw w) _ (by simp only; split_ifs <;> omega)]

lemma hyb_f (w : SWordCat) (p : Fin (Bw w).n) :
    ((hyb w).f p).val = if p.val ≤ w.n then p.val + 1 else w.n + 3 := rfl

/-- **The hybrid is natural.** -/
lemma hyb_nat {a b : SWordCat} (α : a ⟶ b) : hyb a ≫ Bm (Bm α) = Bm α ≫ hyb b := by
  apply SWord.Hom.ext; funext p; apply Fin.ext
  change bv (Bm α).f ((hyb a).f p).val = ((hyb b).f ((Bm α).f p)).val
  rw [hyb_f, hyb_f, Bm_f]
  have hp := p.isLt; change p.val < a.n + 2 at hp
  by_cases h0 : p.val = 0
  · rw [h0, bv_zero]; simp only [Nat.zero_le, ite_true, zero_add]
    rw [bv_mid _ _ (by change 0 < 1 ∧ 1 ≤ a.n + 2; omega)]
    change bv α.f 0 + 1 = 0 + 1
    rw [bv_zero]
  · by_cases hl : p.val = a.n + 1
    · rw [hl, bv_last, ite_eq_right (by omega), ite_eq_right (by omega)]
      change bv (Bm α).f ((Bw a).n + 1) = _
      rw [bv_last]; rfl
    · rw [ite_eq_left (by omega), bv_mid _ _ (by change 0 < p.val + 1 ∧ p.val + 1 ≤ a.n + 2; omega)]
      change bv α.f p.val + 1 = _
      rw [bv_mid _ _ (by omega)]
      have := (α.f ⟨p.val - 1, by omega⟩).isLt
      rw [ite_eq_left (by omega)]

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

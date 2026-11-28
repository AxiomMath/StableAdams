module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.EndpointAction
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.ColumnInsertion
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.SuffixExtension
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The local insertion windows

* `mpm k = - +^k -`, `mpm2 i j = - +^i - +^j -`, and `insIns i j : Ins (mpm (i + j)) (mpm2 i j)`,
  the actual backward-identity insertion (the word map missing the middle negative position);
* `window_s`, `window_s'`: for an insertion `J : Ins s' s` of a negative letter into a word whose
  negative letters from position `a` on are at `a`, at `a + i + 1` (the inserted one) and at the
  end, `s = P (- +^i - +^j -)` and `s' = P (- +^{i+j} -)` with `P = pre s a`; `window_s0`,
  `window_s0'` treat `a = 0`.

These word identities enter the window lemma
`UniverseGeneralHammockComparison.NRU.weak_windowU`.
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

/-! ### The local words -/

/-- **`- +^k -`.** -/
def mpm (k : ℕ) : SWord := ⟨k + 2, fun p => decide (p.val ≠ 0 ∧ p.val ≠ k + 1)⟩

/-- **`- +^i - +^j -`.** -/
def mpm2 (i j : ℕ) : SWord :=
  ⟨i + j + 3, fun p => decide (p.val ≠ 0 ∧ p.val ≠ i + 1 ∧ p.val ≠ i + j + 2)⟩

@[simp] lemma mpm_n (k : ℕ) : (mpm k).n = k + 2 := rfl
@[simp] lemma mpm2_n (i j : ℕ) : (mpm2 i j).n = i + j + 3 := rfl
@[simp] lemma catn (a b : SWord) : (cat a b).n = a.n + b.n := rfl

/-- The prefix of length `a` of a word. -/
def pre (s : SWord) (a : ℕ) (ha : a ≤ s.n) : SWord := ⟨a, fun k => s.s ⟨k.val, by omega⟩⟩

@[simp] lemma pre_n (s : SWord) (a : ℕ) (ha : a ≤ s.n) : (pre s a ha).n = a := rfl

/-- Arithmetic closing tactic for word positions. -/
macro "womega" : tactic =>
  `(tactic| ((try simp only [pre_n, catn, mpm_n, mpm2_n, Fin.val_mk] at *) <;> omega))

/-- **The actual backward-identity insertion** `- +^{i+j} - ⟶ - +^i - +^j -`: the word map
missing the middle negative position `i + 1`. -/
def insIns (i j : ℕ) : Ins (mpm (i + j)) (mpm2 i j) where
  m := i + 1
  hm := by change i + 1 ≤ i + j + 2; womega
  hn := by change i + j + 3 = i + j + 2 + 1; womega
  sgn p := by
    change decide (_ ∧ _ ∧ _) = decide (_ ∧ _)
    rw [decide_eq_decide]
    have := p.isLt; change p.val < i + j + 2 at this
    split_ifs <;> womega

lemma mpm_fp (k : ℕ) : (mpm k).s (fp (show 0 < (mpm k).n by change 0 < k + 2; omega)) = false := by
  simp [mpm, fp]

lemma mpm2_fp (i j : ℕ) :
    (mpm2 i j).s (fp (show 0 < (mpm2 i j).n by change 0 < i + j + 3; omega)) = false := by
  simp [mpm2, fp]

lemma sw_ext {a b : SWord} (hn : a.n = b.n)
    (hs : ∀ (k : ℕ) (h1 : k < a.n) (h2 : k < b.n), a.s ⟨k, h1⟩ = b.s ⟨k, h2⟩) : a = b := by
  obtain ⟨n, f⟩ := a
  obtain ⟨n', f'⟩ := b
  simp only at hn
  subst hn
  have : f = f' := funext fun q => hs q.val q.isLt q.isLt
  subst this; rfl

/-! ### The window words -/

section Window

variable {C : Type u} [Category.{u} C] {W : MorphismProperty C} [W.IsMultiplicative]

variable {s' s : SWord} (J : Ins s' s) (a i j : ℕ) (hn : s.n = a + i + j + 3)
  (hm : J.m = a + i + 1)
  (hs : ∀ p : Fin s.n, a ≤ p.val → (s.s p = false ↔ p.val = a ∨ p.val = a + i + 1 ∨
    p.val = a + i + j + 2))

include hs in
lemma sgn_s (k : ℕ) (h : k < s.n) (hk : a ≤ k) :
    s.s ⟨k, h⟩ = decide (k ≠ a ∧ k ≠ a + i + 1 ∧ k ≠ a + i + j + 2) := by
  have := hs ⟨k, h⟩ hk
  cases hb : s.s ⟨k, h⟩
  · have := this.1 hb; simp only at this; symm; rw [decide_eq_false_iff_not]; omega
  · have h3 := mt this.2 (by rw [hb]; simp)
    symm; rw [decide_eq_true_iff]; simp only at h3; omega

include hn hm hs in
lemma sgn_s' (k : ℕ) (h : k < s'.n) (hk : a ≤ k) :
    s'.s ⟨k, h⟩ = decide (k ≠ a ∧ k ≠ a + i + j + 1) := by
  rw [← J.sgn ⟨k, h⟩]
  have := J.hn
  have e : (⟨if (⟨k, h⟩ : Fin s'.n).val < J.m then k else k + 1, by split_ifs <;> omega⟩ :
      Fin s.n) = ⟨if k < J.m then k else k + 1, by split_ifs <;> omega⟩ := rfl
  rw [e, sgn_s a i j hs _ _ (by split_ifs <;> omega), decide_eq_decide]
  split_ifs <;> omega

include hn hs in
lemma window_s : s = cat (pre s a (by omega)) (mpm2 i j) := by
  refine sw_ext (by change s.n = a + (i + j + 3); omega) fun k h1 h2 => ?_
  by_cases hk : k < a
  · rw [cat_s_lt _ hk]; rfl
  · rw [cat_s_ge _ (by change a ≤ k; omega), sgn_s a i j hs _ _ (by omega)]
    change _ = decide (_ ∧ _ ∧ _)
    rw [decide_eq_decide]; simp only [pre_n]; omega

include hn hm hs in
lemma window_s' : s' = cat (pre s a (by omega)) (mpm (i + j)) := by
  have hn' : s'.n = a + i + j + 2 := by have := J.hn; omega
  refine sw_ext (by change s'.n = a + (i + j + 2); omega) fun k h1 h2 => ?_
  by_cases hk : k < a
  · rw [cat_s_lt _ hk, ← J.sgn ⟨k, h1⟩]
    change s.s _ = s.s _
    congr 1; apply Fin.ext; change (if k < J.m then k else k + 1) = k; rw [ite_eq_left (by omega)]
  · rw [cat_s_ge _ (by change a ≤ k; omega), sgn_s' J a i j hn hm hs _ _ (by omega)]
    change _ = decide (_ ∧ _)
    rw [decide_eq_decide]; simp only [pre_n]; omega

include hn hs in
lemma window_s0 (ha : a = 0) : s = mpm2 i j := by
  refine sw_ext (by change s.n = i + j + 3; omega) fun k h1 h2 => ?_
  rw [sgn_s a i j hs _ _ (by omega)]
  change _ = decide (_ ∧ _ ∧ _)
  rw [decide_eq_decide]; womega

include hn hm hs in
lemma window_s0' (ha : a = 0) : s' = mpm (i + j) := by
  have hn' : s'.n = a + i + j + 2 := by have := J.hn; omega
  refine sw_ext (by change s'.n = i + j + 2; omega) fun k h1 h2 => ?_
  rw [sgn_s' J a i j hn hm hs _ _ (by omega)]
  change _ = decide (_ ∧ _)
  rw [decide_eq_decide]; womega

end Window

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

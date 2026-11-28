module

import all Aesop.Builder.Tactic
import all Mathlib.Tactic.Linarith.Datatypes
import all Mathlib.Tactic.Observe
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.NormalizationSurjective
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ChainDeterminedByWord
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Elementary word maps realize the reduction steps

Every elementary normalization step
of the word of a chain `c : [p] ⥤ Z_s(C, W; x, y)` is realized in the word diagram `A`:

* `mergeMap`: two adjacent positions of equal sign are merged by a surjective word map `σ`, and
  `A(σ)` composes the two columns;
* `delMap`, `delete_eq`: an identity column at position `q` is the image of the chain with
  that column deleted under the injective word map `δ` omitting `q`;
* `hasRedex_word`: a non-reduced word has an identity column or two adjacent equal signs.
-/

open CategoryTheory Quiver

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordReduce

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordRep

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative] {x y : C}
  {p : ℕ} {s : SWord}

/-! ### Redexes of the word of a chain -/

lemma hasRedex_pf (c : Fin (p + 1) ⥤ Ham W s x y) : ∀ (d : ℕ) (hd : 0 + d ≤ s.n),
    HasRedex (pf c 0 d hd) →
      (∃ (q : ℕ) (hq : q < s.n), Column.IsId (col c ⟨q, hq⟩)) ∨
        (∃ (q : ℕ) (hq : q + 1 < s.n), s.s ⟨q, by omega⟩ = s.s ⟨q + 1, hq⟩)
  | 0, _, h => by simp [pf, HasRedex] at h
  | 1, hd, h => by
    change HasRedex (Path.nil.cons (col c ⟨0 + 0, by omega⟩)) at h
    simp only [HasRedex] at h
    exact Or.inl ⟨0, by omega, h⟩
  | d + 2, hd, h => by
    change HasRedex (((pf c 0 d (by omega)).cons (col c ⟨0 + d, by omega⟩)).cons
      (col c ⟨0 + (d + 1), by omega⟩)) at h
    simp only [HasRedex] at h
    rcases h with h | h | h
    · exact hasRedex_pf c (d + 1) (by omega) h
    · exact Or.inl ⟨0 + (d + 1), by omega, h⟩
    · refine Or.inr ⟨0 + d, by omega, ?_⟩
      have h1 := isFwd_col c ⟨0 + d, by omega⟩
      have h2 := isFwd_col c ⟨0 + (d + 1), by omega⟩
      unfold Column.SameDir at h
      rw [h1, h2] at h
      exact h

lemma hasRedex_word (c : Fin (p + 1) ⥤ Ham W s x y) (h : ¬ RelativeCategoryHammocks.Hammock.IsReduced (word c)) :
    (∃ (q : ℕ) (hq : q < s.n), Column.IsId (col c ⟨q, hq⟩)) ∨
      (∃ (q : ℕ) (hq : q + 1 < s.n), s.s ⟨q, by omega⟩ = s.s ⟨q + 1, hq⟩) := by
  rw [RelativeCategoryHammocks.Hammock.isReduced_iff, not_not] at h
  have key : ∀ {a b a' b' : VChain W p} (ha : a = a') (hb : b = b') (r : Path a b),
      HasRedex (r.cast ha hb) → HasRedex r := by
    intro a b a' b' ha hb r hr; subst ha hb; exact hr
  exact hasRedex_pf c s.n (by omega) (key _ _ _ h)

/-! ### Merging two adjacent positions of equal sign -/

/-- The word with positions `q, q + 1` merged. -/
def mergeWord (s : SWord) (q : ℕ) (hq : q + 1 < s.n) : SWord :=
  ⟨s.n - 1, fun r => s.s ⟨if r.val ≤ q then r.val else r.val + 1, by split_ifs <;> omega⟩⟩

/-- The merging word map `σ : s ⟶ s'`. -/
def mergeMap (s : SWord) (q : ℕ) (hq : q + 1 < s.n) (hs : s.s ⟨q, by omega⟩ = s.s ⟨q + 1, hq⟩) :
    (s : SWordCat) ⟶ (mergeWord s q hq : SWordCat) where
  f i := ⟨if i.val ≤ q then i.val else i.val - 1, by
    change _ < s.n - 1; split_ifs <;> omega⟩
  mono i j hij := by
    change (if i.val ≤ q then i.val else i.val - 1) ≤ (if j.val ≤ q then j.val else j.val - 1)
    have : i.val ≤ j.val := hij
    split_ifs <;> omega
  sign i := by
    change s.s ⟨if (if i.val ≤ q then i.val else i.val - 1) ≤ q then
      (if i.val ≤ q then i.val else i.val - 1) else (if i.val ≤ q then i.val else i.val - 1) + 1,
        _⟩ = s.s i
    by_cases h1 : i.val ≤ q
    · simp only [h1, ite_true]
    · by_cases h2 : i.val = q + 1
      · have e : (⟨if (if i.val ≤ q then i.val else i.val - 1) ≤ q then
            (if i.val ≤ q then i.val else i.val - 1) else
              (if i.val ≤ q then i.val else i.val - 1) + 1, by split_ifs <;> omega⟩ :
            Fin s.n) = ⟨q, by omega⟩ := Fin.ext (by simp only [h1, ite_false]; split_ifs <;> omega)
        rw [e, hs]
        congr 1; ext; simp [h2]
      · congr 1; ext; simp only [h1, ite_false]; split_ifs <;> omega

lemma mergeWord_n (s : SWord) (q : ℕ) (hq : q + 1 < s.n) : (mergeWord s q hq).n < s.n := by
  change s.n - 1 < s.n; omega

/-! ### Deleting an identity column -/

/-- The presented word of `c` with the column at `q` deleted. -/
noncomputable def delNW (c : Fin (p + 1) ⥤ Ham W s x y) (q : ℕ) (hq : q < s.n)
    (hid : Column.IsId (col c ⟨q, hq⟩)) : NW (VChain.const (W := W) p x) (VChain.const p y) := by
  classical
  have hqq : vtx c q (by omega) = vtx c (q + 1) hq := isId_eq hid
  let V : ℕ → VChain W p := fun i =>
    if h : i ≤ q then vtx c i (by omega) else if h' : i + 1 ≤ s.n then vtx c (i + 1) h'
      else VChain.const p y
  have hV1 : ∀ i (h : i ≤ q), V i = vtx c i (by omega) := fun i h => dite_eq_left h
  have hV2 : ∀ i (h : q < i) (h' : i + 1 ≤ s.n), V i = vtx c (i + 1) h' := fun i h h' => by
    change dite _ _ _ = _
    rw [dite_eq_right (by omega), dite_eq_left h']
  exact
    { n := s.n - 1
      V := V
      E := fun i hi =>
        if h : i < q then
          Quiver.Hom.cast (hV1 i (by omega)).symm (hV1 (i + 1) (by omega)).symm
            (col c ⟨i, by omega⟩ : vtx c i (by omega) ⟶ vtx c (i + 1) (by omega))
        else if h' : i = q then
          Quiver.Hom.cast
            ((hqq.symm.trans (vtx_congr c h'.symm (by omega) (by omega))).trans (hV1 i h'.le).symm)
            ((vtx_congr c (by omega) (by omega) (by omega)).trans
              (hV2 (i + 1) (by omega) (by omega)).symm)
            (col c ⟨q + 1, by omega⟩ : vtx c (q + 1) (by omega) ⟶ vtx c (q + 1 + 1) (by omega))
        else Quiver.Hom.cast (hV2 i (by omega) (by omega)).symm
            (hV2 (i + 1) (by omega) (by omega)).symm
            (col c ⟨i + 1, by omega⟩ : vtx c (i + 1) (by omega) ⟶ vtx c (i + 1 + 1) (by omega))
      h0 := (hV1 0 (Nat.zero_le _)).trans (vtx_zero c)
      hn := by
        by_cases h : s.n - 1 ≤ q
        · rw [hV1 _ h]
          have : s.n - 1 = q := by omega
          refine (vtx_congr c this _ _).trans (hqq.trans ?_)
          exact (vtx_congr c (by omega) _ _).trans (vtx_last c)
        · rw [hV2 _ (by omega) (by omega)]
          exact (vtx_congr c (by omega) _ _).trans (vtx_last c) }

section Delete

variable (c : Fin (p + 1) ⥤ Ham W s x y) (q : ℕ) (hq : q < s.n)
  (hid : Column.IsId (col c ⟨q, hq⟩))

lemma delNW_n : (delNW c q hq hid).n = s.n - 1 := (rfl)

lemma delNW_V1 (i : ℕ) (h : i ≤ q) : (delNW c q hq hid).V i = vtx c i (by omega) := by
  unfold delNW; exact dite_eq_left h

lemma delNW_V2 (i : ℕ) (h : q < i) (h' : i + 1 ≤ s.n) :
    (delNW c q hq hid).V i = vtx c (i + 1) h' := by
  unfold delNW
  change dite _ _ _ = _
  rw [dite_eq_right (by omega), dite_eq_left h']

lemma delNW_E (i : ℕ) (hi : i < s.n - 1) :
    HEq ((delNW c q hq hid).E i hi)
      (col c ⟨if i < q then i else i + 1, by split_ifs <;> omega⟩) := by
  unfold delNW
  change HEq (dite _ _ _) _
  by_cases h1 : i < q
  · rw [dite_eq_left h1]
    exact (Quiver.Hom.cast_heq _ _ _).trans (col_heq_idx c (by simp [h1]) _ _)
  · rw [dite_eq_right h1]
    by_cases h2 : i = q
    · rw [dite_eq_left h2]
      exact (Quiver.Hom.cast_heq _ _ _).trans (col_heq_idx c (by simp [h1, h2]) _ _)
    · rw [dite_eq_right h2]
      exact (Quiver.Hom.cast_heq _ _ _).trans (col_heq_idx c (by simp [h1]) _ _)

include hid in
lemma hqq : vtx c q (by omega) = vtx c (q + 1) hq := isId_eq hid

/-- The vertex of `c` over the vertex `i` of the shorter word. -/
lemma delNW_V (i : ℕ) (hi : i ≤ s.n - 1) :
    (delNW c q hq hid).V i = vtx c (if i < q then i else i + 1) (by split_ifs <;> omega) := by
  by_cases h : i < q
  · rw [delNW_V1 c q hq hid i h.le]; exact vtx_congr c (by simp [h]) _ _
  · by_cases h' : i = q
    · rw [delNW_V1 c q hq hid _ (by omega)]
      exact (vtx_congr c h' _ _).trans ((hqq c _ hq hid).trans (vtx_congr c (by simp [h']) _ _))
    · rw [delNW_V2 c q hq hid i (by omega) (by omega)]; exact vtx_congr c (by simp [h]) _ _

lemma delNW_tgt (i : ℕ) (hi : i < s.n - 1) :
    (delNW c q hq hid).V (i + 1) =
      vtx c ((if i < q then i else i + 1) + 1) (by split_ifs <;> omega) := by
  by_cases h : i < q
  · rw [delNW_V1 c q hq hid (i + 1) (by omega)]; exact vtx_congr c (by simp [h]) _ _
  · rw [delNW_V2 c q hq hid (i + 1) (by omega) (by omega)]; exact vtx_congr c (by simp [h]) _ _

/-- The injective word map omitting position `q`. -/
def delMap : (sw (delNW c q hq hid) : SWordCat) ⟶ (s : SWordCat) where
  f r := ⟨if r.val < q then r.val else r.val + 1, by
    have := r.isLt
    have hn : (sw (delNW c q hq hid)).n = s.n - 1 := rfl
    split_ifs <;> omega⟩
  mono i j hij := by
    change (if i.val < q then i.val else i.val + 1) ≤ (if j.val < q then j.val else j.val + 1)
    have : i.val ≤ j.val := hij
    split_ifs <;> omega
  sign r := by
    have hr := r.isLt
    change r.val < s.n - 1 at hr
    have h1 := delNW_E c q hq hid r.val hr
    have := isFwd_heq (delNW_V c q hq hid r.val (by omega))
      (delNW_tgt c q hq hid r.val hr) _ _ h1
    rw [isFwd_col] at this
    exact this.symm

lemma vmap_delMap (j : Fin (s.n + 1)) :
    (vmap (delMap c q hq hid) j).val = if j.val ≤ q then j.val else j.val - 1 := by
  have hv : ∀ m : ℕ, (hm : m < (sw (delNW c q hq hid)).n + 1) →
      (∀ r : Fin (sw (delNW c q hq hid)).n, (r.val < q ∧ r.val < j.val ∨ q ≤ r.val ∧ r.val + 1 < j.val)
        ↔ r.val < m) → (vmap (delMap c q hq hid) j).val = m := by
    intro m hm H
    have := vmap_ext (x := vmap (delMap c q hq hid) j) (y := ⟨m, hm⟩) fun r => by
      rw [lt_vmap_iff]
      change (if r.val < q then r.val else r.val + 1) < j.val ↔ r.val < m
      rw [← H r]
      split_ifs <;> omega
    exact congrArg Fin.val this
  have hj := j.isLt
  have hn : (sw (delNW c q hq hid)).n = s.n - 1 := rfl
  refine hv _ (by change _ < s.n - 1 + 1; split_ifs <;> omega) fun r => ?_
  have := r.isLt
  split_ifs <;> omega

end Delete

omit [W.IsMultiplicative] in
lemma fApp_heq {F F' G G' : VChain W p} (hF : F = F') (hG : G = G') (e : Column F G)
    (e' : Column F' G') (he : HEq e e') (h : e.IsFwd = true) (h' : e'.IsFwd = true)
    (k : Fin (p + 1)) : HEq (fApp e h k) (fApp e' h' k) := by
  subst hF hG; obtain rfl := eq_of_heq he; rfl

omit [W.IsMultiplicative] in
lemma bApp_heq {F F' G G' : VChain W p} (hF : F = F') (hG : G = G') (e : Column F G)
    (e' : Column F' G') (he : HEq e e') (h : e.IsFwd = false) (h' : e'.IsFwd = false)
    (k : Fin (p + 1)) : HEq (bApp e h k) (bApp e' h' k) := by
  subst hF hG; obtain rfl := eq_of_heq he; rfl

omit [W.IsMultiplicative] in
lemma fApp_of_eq {F G : VChain W p} {e : Column F G} {α : F.F ⟶ G.F} (h : e = Column.fwd α)
    (hf : e.IsFwd = true) (k : Fin (p + 1)) : fApp e hf k = α.app k := by
  subst h; rfl

omit [W.IsMultiplicative] in
lemma bApp_of_eq {F G : VChain W p} {e : Column F G} {β : G.F ⟶ F.F} {hβ : ∀ k, W (β.app k)}
    (h : e = Column.bwd β hβ) (hf : e.IsFwd = false) (k : Fin (p + 1)) : bApp e hf k = β.app k := by
  subst h; rfl

omit [W.IsMultiplicative] in
lemma isId_heq {F F' G G' : VChain W p} (hF : F = F') (hG : G = G') (e : Column F G)
    (e' : Column F' G') (he : Column.IsId e) (he' : Column.IsId e') (hdir : e.IsFwd = e'.IsFwd) :
    HEq e e' := by
  cases he with
  | fwd =>
    cases he' with
    | fwd => subst hF; rfl
    | bwd _ => exact absurd hdir (by simp [Column.IsFwd])
  | bwd h =>
    cases he' with
    | fwd => exact absurd hdir (by simp [Column.IsFwd])
    | bwd _ => subst hF; rfl

section DeleteEq

variable (c : Fin (p + 1) ⥤ Ham W s x y) (q : ℕ) (hq : q < s.n)
  (hid : Column.IsId (col c ⟨q, hq⟩))

lemma chain_delete (j : Fin (s.n + 1)) :
    chain (tr (delNW c q hq hid) ⋙ wordMap W (delMap c q hq hid) x y) (toV j) =
      chain c (toV j) := by
  have hm := vmap_delMap c q hq hid j
  have hj := j.isLt
  change (delNW c q hq hid).V (vmap (delMap c q hq hid) j).val = vtx c j.val (by omega)
  refine (delNW_V c q hq hid _ (by
    have := (vmap (delMap c q hq hid) j).isLt; change _ < s.n - 1 + 1 at this; omega)).trans ?_
  by_cases h1 : j.val ≤ q
  · rw [ite_eq_left h1] at hm
    by_cases h2 : j.val < q
    · exact vtx_congr c (by rw [hm, ite_eq_left h2]) _ _
    · have : j.val = q := by omega
      refine (vtx_congr c (show (if (vmap (delMap c q hq hid) j).val < q then
        (vmap (delMap c q hq hid) j).val else (vmap (delMap c q hq hid) j).val + 1) = q + 1 by
          rw [hm, ite_eq_right h2, this]) _ hq).trans ?_
      exact (hqq c q hq hid).symm.trans (vtx_congr c this.symm _ _)
  · rw [ite_eq_right h1] at hm
    exact vtx_congr c (by rw [hm, ite_eq_right (by omega)]; omega) _ _

/-- **Deleting an identity column**: `c` is the image under the injective word map omitting the
identity column of the chain with that column deleted. -/
theorem delete_eq : tr (delNW c q hq hid) ⋙ wordMap W (delMap c q hq hid) x y = c := by
  refine chain_ext (fun i => chain_delete c q hq hid i) (fun j => ?_)
  have hcs := chain_delete c q hq hid j.castSucc
  have hsu := chain_delete c q hq hid j.succ
  have hmcs := vmap_delMap c q hq hid j.castSucc
  have hmsu := vmap_delMap c q hq hid j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hmcs hmsu
  by_cases hjq : j.val = q
  · -- the omitted position: both columns are identities
    have hvm : vmap (delMap c q hq hid) j.castSucc = vmap (delMap c q hq hid) j.succ :=
      Fin.ext (by rw [hmcs, hmsu, ite_eq_left (by omega), ite_eq_right (by omega)]; omega)
    have hidc : Column.IsId (col c j) := by
      have : j = ⟨q, hq⟩ := Fin.ext hjq
      subst this; exact hid
    refine isId_heq hcs hsu _ _ ?_ hidc (by rw [isFwd_col, isFwd_col])
    have hVV : chain (tr (delNW c q hq hid) ⋙ wordMap W (delMap c q hq hid) x y)
        (toV j.castSucc) = chain (tr (delNW c q hq hid) ⋙ wordMap W (delMap c q hq hid) x y)
          (toV j.succ) := hcs.trans ((isId_eq hidc).trans hsu.symm)
    by_cases hs : s.s j = true
    · rw [col_fwd _ _ hs]
      refine isId_fwd_of hVV _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W (delMap c q hq hid) x y).obj
        (tr (delNW c q hq hid) |>.obj k)).G).map (fwdGen s j hs).toPath) _
      erw [Paths.lift_toPath, wordMap_G_map]
      exact (lift_heq rfl (congrArg toV hvm.symm) _ Path.nil _).trans
        (heq_of_eq (Paths.lift_nil _ _))
    · have hs' : s.s j = false := by simpa using hs
      rw [col_bwd _ _ hs']
      refine isId_bwd_of hVV _ _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W (delMap c q hq hid) x y).obj
        (tr (delNW c q hq hid) |>.obj k)).G).map (bwdGen s j hs').toPath) _
      erw [Paths.lift_toPath, wordMap_G_map]
      exact (lift_heq (congrArg toV hvm.symm) rfl _ Path.nil _).trans
        (heq_of_eq (Paths.lift_nil _ _))
  · -- a retained position: a fiber with one element
    let r : ℕ := if j.val < q then j.val else j.val - 1
    have hn' : (sw (delNW c q hq hid)).n = s.n - 1 := rfl
    have hr : r < (sw (delNW c q hq hid)).n := by
      have := j.isLt; simp only [r]; split_ifs <;> omega
    have hδ : (delMap c q hq hid).f ⟨r, hr⟩ = j := Fin.ext (by
      change (if r < q then r else r + 1) = j.val
      simp only [r]; split_ifs <;> omega)
    have hcsv : vmap (delMap c q hq hid) j.castSucc = (⟨r, by omega⟩ : Fin _) :=
      Fin.ext (by rw [hmcs]; simp only [r]; split_ifs <;> omega)
    have hsuv : vmap (delMap c q hq hid) j.succ = (⟨r + 1, by omega⟩ : Fin _) :=
      Fin.ext (by rw [hmsu]; simp only [r]; split_ifs <;> omega)
    have hsgn : (sw (delNW c q hq hid)).s ⟨r, hr⟩ = s.s j := by
      rw [← (delMap c q hq hid).sign ⟨r, hr⟩, hδ]
    have hEc : HEq ((delNW c q hq hid).E r hr) (col c j) :=
      (delNW_E c q hq hid r hr).trans (col_heq_idx c (by simp only [r]; split_ifs <;> omega) _ _)
    have hsrc := delNW_V c q hq hid r (by omega)
    have htgt := delNW_tgt c q hq hid r hr
    have hidx : (if r < q then r else r + 1) = j.val := by simp only [r]; split_ifs <;> omega
    by_cases hs : s.s j = true
    · rw [col_fwd _ _ hs, col_fwd c _ hs]
      refine col_fwd_heq2 hcs hsu _ _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W (delMap c q hq hid) x y).obj
        (tr (delNW c q hq hid) |>.obj k)).G).map (fwdGen s j hs).toPath)
          ((Paths.lift (c.obj k).G).map (fwdGen s j hs).toPath)
      erw [Paths.lift_toPath, wordMap_G_map]
      have hr' : (sw (delNW c q hq hid)).s ⟨r, hr⟩ = true := hsgn.trans hs
      refine (lift_heq (congrArg toV hcsv) (congrArg toV hsuv) _
        (fwdGen (sw (delNW c q hq hid)) ⟨r, hr⟩ hr').toPath _).trans ?_
      erw [Paths.lift_toPath]
      change HEq ((trG (delNW c q hq hid) k).map _) _
      refine (heq_of_eq (trG_map_fwd (delNW c q hq hid) k ⟨r, hr⟩ hr')).trans ?_
      refine (fApp_heq (hsrc.trans (vtx_congr c hidx _ (Nat.le_of_lt j.isLt)))
        (htgt.trans (vtx_congr c (by rw [hidx]) _ j.isLt)) _ _ hEc _ (by rw [isFwd_col]; exact hs) k).trans ?_
      exact heq_of_eq (fApp_of_eq (col_fwd c j hs) _ k)
    · have hs' : s.s j = false := by simpa using hs
      rw [col_bwd _ _ hs', col_bwd c _ hs']
      refine col_bwd_heq2 hcs hsu _ _ _ _ fun k => ?_
      change HEq ((Paths.lift ((wordMap W (delMap c q hq hid) x y).obj
        (tr (delNW c q hq hid) |>.obj k)).G).map (bwdGen s j hs').toPath)
          ((Paths.lift (c.obj k).G).map (bwdGen s j hs').toPath)
      erw [Paths.lift_toPath, wordMap_G_map]
      have hr' : (sw (delNW c q hq hid)).s ⟨r, hr⟩ = false := hsgn.trans hs'
      refine (lift_heq (congrArg toV hsuv) (congrArg toV hcsv) _
        (bwdGen (sw (delNW c q hq hid)) ⟨r, hr⟩ hr').toPath _).trans ?_
      erw [Paths.lift_toPath]
      change HEq ((trG (delNW c q hq hid) k).map _) _
      refine (heq_of_eq (trG_map_bwd (delNW c q hq hid) k ⟨r, hr⟩ hr')).trans ?_
      refine (bApp_heq (hsrc.trans (vtx_congr c hidx _ (Nat.le_of_lt j.isLt)))
        (htgt.trans (vtx_congr c (by rw [hidx]) _ j.isLt)) _ _ hEc _ (by rw [isFwd_col]; exact hs') k).trans ?_
      exact heq_of_eq (bApp_of_eq (col_bwd c j hs') _ k)

end DeleteEq

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordReduce

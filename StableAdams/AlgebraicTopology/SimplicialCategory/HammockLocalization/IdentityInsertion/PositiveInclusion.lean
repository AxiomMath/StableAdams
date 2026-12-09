module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.Window
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PrefixExtension
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PaddedWord

@[expose] public section

/-!
# Deleting a position of a signed word

Word combinatorics for the objectwise weakness of the positive-position inclusion:

* `delW w q`: the word `w` with the position `q` deleted, and `delIns w q : Ins (delW w q) w`,
  the word map missing `q`;
* `BIns I : Ins (- s' -) (- s -)`: the padded insertion, with `Bm I.map = (BIns I).map`
  (`Bm_ins`);
* `isIso_of_bijective`: a bijective word map is an isomorphism;
* `factor`: a word map whose image misses `q` factors through the deletion of `q`
  (`factor_comp`).
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins

/-! ### Deleting a position -/

/-- The word `w` with the position `q` deleted. -/
def delW (w : SWord) (q : Fin w.n) : SWord :=
  ⟨w.n - 1, fun k => w.s ⟨if k.val < q.val then k.val else k.val + 1, by
    have := k.isLt; have := q.isLt; split_ifs <;> omega⟩⟩

/-- The word map `delW w q ⟶ w` missing `q`. -/
def delIns (w : SWord) (q : Fin w.n) : Ins (delW w q) w where
  m := q.val
  hm := by change q.val ≤ w.n - 1; have := q.isLt; omega
  hn := by change w.n = w.n - 1 + 1; have := q.isLt; omega
  sgn _ := rfl

/-- The padded insertion `- s' - ⟶ - s -`. -/
def BIns {s' s : SWord} (I : Ins s' s) : Ins (Bw s') (Bw s) where
  m := I.m + 1
  hm := by have := I.hm; change I.m + 1 ≤ s'.n + 2; omega
  hn := by have := I.hn; change s.n + 2 = s'.n + 2 + 1; omega
  sgn p := by
    have hn := I.hn; have hm := I.hm; have hp := p.isLt; change p.val < s'.n + 2 at hp
    by_cases h : 0 < p.val ∧ p.val ≤ s'.n
    · rw [Bw_s_mid s' p h, Bw_s_mid s _ (by simp only; split_ifs <;> omega), ← I.sgn]
      congr 1; apply Fin.ext; simp only; split_ifs <;> omega
    · rw [Bw_s_end s' p h, Bw_s_end s _ (by simp only; split_ifs <;> omega)]

/-- **Padding commutes with insertions.** -/
lemma Bm_ins {s' s : SWord} (I : Ins s' s) : Bm I.map = (BIns I).map := by
  apply SWord.Hom.ext; funext p; apply Fin.ext
  have hn := I.hn; have hm := I.hm; have hp := p.isLt; change p.val < s'.n + 2 at hp
  change bv I.map.f p.val = if p.val < I.m + 1 then p.val else p.val + 1
  unfold bv
  split_ifs with h1 h2 h3 h4 <;>
    (try change (if p.val - 1 < I.m then p.val - 1 else p.val - 1 + 1) + 1 = _) <;>
    (try split_ifs) <;> omega

/-! ### Isomorphisms of words -/

/-- A bijective word map is an isomorphism. -/
lemma isIso_of_bijective {u w : SWordCat} (ι : u ⟶ w) (h : Function.Bijective ι.f) : IsIso ι := by
  let e := Equiv.ofBijective _ h
  have hsm : StrictMono ι.f := ι.mono.strictMono_of_injective h.1
  let inv : w ⟶ u :=
    { f := e.symm
      mono := fun a b hab => by
        by_contra hc
        have := hsm (lt_of_not_ge hc)
        rw [show ι.f (e.symm b) = b from e.apply_symm_apply b,
          show ι.f (e.symm a) = a from e.apply_symm_apply a] at this
        exact absurd hab (not_le.2 this)
      sign := fun p => by
        rw [← ι.sign (e.symm p)]
        congr 1; exact e.apply_symm_apply p }
  refine ⟨inv, ?_, ?_⟩
  · apply SWord.Hom.ext; funext k; exact e.symm_apply_apply k
  · apply SWord.Hom.ext; funext k; exact e.apply_symm_apply k

/-! ### Factoring through a deletion -/

section Induction

variable {C : Type u} [Category.{u} C] {W : MorphismProperty C} [W.IsMultiplicative]
  (H : ∀ (i j : ℕ) (x y : C),
    SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A W x y).map (insIns i j).map))

/-- The factorization of `ι` through the deletion of a position outside its image. -/
def factor {u w : SWordCat} (ι : u ⟶ w) (q : Fin w.n) (hq : ∀ k, ι.f k ≠ q) :
    u ⟶ (delW w q : SWordCat) where
  f k := ⟨if (ι.f k).val < q.val then (ι.f k).val else (ι.f k).val - 1, by
    change _ < w.n - 1
    have := (ι.f k).isLt; have := q.isLt
    have : (ι.f k).val ≠ q.val := fun h => hq k (Fin.ext h)
    split_ifs <;> omega⟩
  mono a b hab := by
    have h1 := ι.mono hab
    have : (ι.f a).val ≤ (ι.f b).val := h1
    change (if (ι.f a).val < q.val then (ι.f a).val else (ι.f a).val - 1) ≤
      (if (ι.f b).val < q.val then (ι.f b).val else (ι.f b).val - 1)
    have hne := fun k => (show (ι.f k).val ≠ q.val from fun h => hq k (Fin.ext h))
    have := hne a; have := hne b
    split_ifs <;> omega
  sign k := by
    rw [← ι.sign k]
    change w.s _ = _
    congr 1; apply Fin.ext
    have : (ι.f k).val ≠ q.val := fun h => hq k (Fin.ext h)
    simp only; split_ifs <;> omega

lemma factor_comp {u w : SWordCat} (ι : u ⟶ w) (q : Fin w.n) (hq : ∀ k, ι.f k ≠ q) :
    factor ι q hq ≫ (delIns w q).map = ι := by
  apply SWord.Hom.ext; funext k; apply Fin.ext
  have : (ι.f k).val ≠ q.val := fun h => hq k (Fin.ext h)
  change (if (if (ι.f k).val < q.val then (ι.f k).val else (ι.f k).val - 1) < q.val then
    (if (ι.f k).val < q.val then (ι.f k).val else (ι.f k).val - 1) else
    (if (ι.f k).val < q.val then (ι.f k).val else (ι.f k).val - 1) + 1) = _
  split_ifs <;> omega

end Induction

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

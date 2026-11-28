module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.NormalizedReduction
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.EndpointAction
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.Window
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ProperColimit
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.Proper
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PositiveInclusion
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.ExtensionUniversePolymorphic
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-sided insertion calculus gives the actual normalized reduction, arbitrary universes

Let `C : Type u` with `Category.{v} C` be an ordinary relative category, `W` multiplicative.
Suppose the actual backward-identity insertion `NZ_{-+^{i+j}-}(x, y) → NZ_{-+^i-+^j-}(x, y)`
(`(A W x y).map (insIns i j).map`) is weak for all `i, j ≥ 0` and all endpoints. Then the actual
normalization map `NZ_{-+-}(C, W; x, y) → H(C, W)(x, y)`
(`SignedWordHammockColimit.WordNorm.normMap W (mpm 1) x y`, a map in `SSet.{max u v}`) is weak
(`two_sided_word_calculus_actual_normalized_reduction_univ2`).

Proof:
* `weak_windowU`: weakness of the local insertions `insIns i j` gives weakness of every insertion
  window, the external prefix being split off by
  `UniverseGeneralHammockComparison.InsU.weak_insF_catRU`;
* `ξ : E → D'` is objectwise weak (`weak_xi_appU`, by induction on the negative positions,
  `weak_xiU`) and both diagrams are proper (`isProper_Ed`, `isProper_Dp`), so `colim ξ` is weak
  (`ReducedSuspensionCWStructure` proper-word colimit invariance);
* `colim E ≅ λ(- + -)` (`coconeE_isColimitU`); under it the map to `K = colim D'` is the
  summand inclusion at the word `+`;
* normalization of padded words `cK : K → H(C, W)(x, y)` is weak (`weak_cK`), and `cK` composed
  with the summand inclusion is the normalization of `- + -`.
-/

open CategoryTheory Limits

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.NRU

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.InsU
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.SignedWord

/-! ### Insertion functors versus word-map functors -/

section Conv

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- **An insertion functor is weak on nerves iff the actual word-map functor is.** -/
theorem weak_insF_iffU {s' s : SWord} (I : Ins s' s) (x y : C) :
    SSetW.IsWeakEquivalence (nerveMap (insF (W := W) I x y)) ↔
      SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A W x y).map I.map) :=
  (RestrictedEndRoofComparison.NZ.weak_iff_of_zigzag (Relation.EqvGen.rel _ _
    (RestrictedEndRoofComparison.NZ.cyl_natHtpy (insNat (W := W) I x y)))).symm

/-- Transport of weakness of insertions along equalities of words. -/
lemma weak_insF_of_eqU {s₁' s₁ s₂' s₂ : SWord} (h' : s₁' = s₂') (h : s₁ = s₂) (I : Ins s₁' s₁)
    (J : Ins s₂' s₂) (hm : I.m = J.m) (x y : C)
    (hJ : SSetW.IsWeakEquivalence (nerveMap (insF (W := W) J x y))) :
    SSetW.IsWeakEquivalence (nerveMap (insF (W := W) I x y)) := by
  subst h' h
  obtain rfl : I = J := by
    cases I; cases J
    simp only at hm
    subst hm
    rfl
  exact hJ

end Conv

/-! ### The window lemma -/

section Window

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

variable {s' s : SWord} (J : Ins s' s) (a i j : ℕ) (hn : s.n = a + i + j + 3)
  (hm : J.m = a + i + 1)
  (hs : ∀ p : Fin s.n, a ≤ p.val → (s.s p = false ↔ p.val = a ∨ p.val = a + i + 1 ∨
    p.val = a + i + j + 2))

include hn hm hs in
/-- **The window lemma.** -/
theorem weak_windowU
    (H : ∀ (i j : ℕ) (x y : C),
      SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A W x y).map (insIns i j).map))
    (x y : C) : SSetW.IsWeakEquivalence (nerveMap (insF (W := W) J x y)) := by
  have Hl : ∀ x y : C, SSetW.IsWeakEquivalence (nerveMap (insF (W := W) (insIns i j) x y)) :=
    fun x y => (weak_insF_iffU _ x y).2 (H i j x y)
  by_cases ha : a = 0
  · exact weak_insF_of_eqU (window_s0' J a i j hn hm hs ha) (window_s0 a i j hn hs ha) J
      (insIns i j) (by rw [hm, ha]; change 0 + i + 1 = i + 1; omega) x y (Hl x y)
  · have hP : 0 < (pre s a (by omega)).n := by change 0 < a; omega
    refine weak_insF_of_eqU (window_s' J a i j hn hm hs) (window_s J a i j hn hs) J
      (catInsR (pre s a (by omega)) (insIns i j)) (by rw [hm]; change _ = a + (i + 1); omega) x y ?_
    exact weak_insF_catRU (insIns i j) (by change 0 < i + 1; omega)
      (by change 0 < i + j + 2; omega) (by change 0 < i + j + 3; omega) (mpm_fp _) (mpm2_fp _ _)
      _ hP x y (fun z => Hl z y)

end Window

/-! ### The induction -/

section Induction

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  (H : ∀ (i j : ℕ) (x y : C),
    SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A W x y).map (insIns i j).map))

include H in
/-- **Objectwise weakness**: for an injection `ι : u ⟶ w` from an all-positive word onto the
positive positions of `w`, `λ(B ι)` is weak. -/
theorem weak_xiU (u : SWordCat) (hu : ∀ k, u.s k = true) :
    ∀ (n : ℕ) (w : SWordCat) (ι : u ⟶ w), w.n - u.n = n → Function.Injective ι.f →
      (∀ p : Fin w.n, w.s p = true → p ∈ Set.range ι.f) → ∀ x y : C,
        SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A W x y).map (Bm ι)) := by
  intro n
  induction n with
  | zero =>
    intro w ι hn hinj _ x y
    have hcard : u.n ≤ w.n := by simpa using Fintype.card_le_of_injective _ hinj
    have hbij : Function.Bijective ι.f :=
      (Fintype.bijective_iff_injective_and_card ι.f).2 ⟨hinj, by simp; omega⟩
    have h0 := isIso_of_bijective ι hbij
    have h1 : IsIso (Bf.map ι) := Functor.map_isIso _ _
    have h2 : IsIso ((SignedWordHammockDiagram.SignedWord.A W x y).map (Bf.map ι)) := Functor.map_isIso _ _
    exact @SSetW.isWeakEquivalence_of_isIso _ _ _ h2
  | succ n ih =>
    intro w ι hn hinj himg x y
    -- a negative position exists
    have hne : (Finset.univ.filter fun p : Fin w.n => w.s p = false).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      have hsurj : Function.Surjective ι.f := fun p => by
        obtain ⟨k, hk⟩ := himg p (by simpa using hc (Finset.mem_univ p))
        exact ⟨k, hk⟩
      have := Fintype.card_le_of_surjective _ hsurj
      simp at this; omega
    let q := (Finset.univ.filter fun p : Fin w.n => w.s p = false).max' hne
    have hq : w.s q = false := by
      have := Finset.max'_mem _ hne; simpa using this
    have hqmax : ∀ p : Fin w.n, q < p → w.s p = true := by
      intro p hp
      by_contra hc
      have : p ∈ Finset.univ.filter fun p : Fin w.n => w.s p = false := by simpa using hc
      exact absurd (Finset.le_max' _ p this) (not_le.2 hp)
    have hιq : ∀ k, ι.f k ≠ q := fun k h => by
      have := ι.sign k; rw [h, hq, hu] at this
      exact Bool.noConfusion this
    have hqv : q.val < w.n := q.isLt
    -- the previous negative position
    let N := Finset.univ.filter fun p : Fin w.n => w.s p = false ∧ p < q
    let a := N.sup fun p => p.val + 1
    have ha_le : a ≤ q.val := Finset.sup_le fun p hp => by
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have := hp.2; rw [Fin.lt_def] at this; omega
    have hle_a : ∀ p : Fin w.n, w.s p = false → p < q → p.val + 1 ≤ a := fun p h1 h2 =>
      Finset.le_sup (f := fun p : Fin w.n => p.val + 1) (by
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩)
    have ha_neg : 0 < a → ∃ p : Fin w.n, w.s p = false ∧ p.val + 1 = a := by
      intro ha
      have hN : N.Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty] at hc
        have : a = 0 := by simp only [a, hc, Finset.sup_empty]; rfl
        omega
      obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup N hN (fun p => p.val + 1)
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p, hp.1, hpe.symm⟩
    -- the window
    have hs : ∀ p : Fin (Bw w).n, a ≤ p.val → ((Bw w).s p = false ↔ p.val = a ∨
        p.val = a + (q.val - a) + 1 ∨ p.val = a + (q.val - a) + (w.n - q.val - 1) + 2) := by
      intro p hp
      have hpl := p.isLt; change p.val < w.n + 2 at hpl
      by_cases hmid : 0 < p.val ∧ p.val ≤ w.n
      · rw [Bw_s_mid w p hmid]
        constructor
        · intro hr
          by_cases hrq : p.val - 1 = q.val
          · right; left; omega
          · rcases Nat.lt_or_gt_of_ne hrq with hlt | hgt
            · have := hle_a ⟨p.val - 1, by omega⟩ hr (Fin.mk_lt_mk.2 hlt)
              left; simp only at this; omega
            · have := hqmax ⟨p.val - 1, by omega⟩ (Fin.mk_lt_mk.2 hgt)
              rw [hr] at this; exact absurd this Bool.noConfusion
        · rintro (h | h | h)
          · obtain ⟨p0, hp0, hp0a⟩ := ha_neg (by omega)
            rw [show (⟨p.val - 1, by omega⟩ : Fin w.n) = p0 from Fin.ext (by simp only; omega)]
            exact hp0
          · rw [show (⟨p.val - 1, by omega⟩ : Fin w.n) = q from Fin.ext (by simp only; omega)]
            exact hq
          · omega
      · rw [Bw_s_end w p hmid]
        simp only [true_iff]
        by_cases h0 : p.val = 0
        · left; omega
        · right; right; omega
    let J := BIns (delIns w q)
    have hwin := weak_windowU (W := W) J a (q.val - a) (w.n - q.val - 1)
      (by change w.n + 2 = _; omega) (by change q.val + 1 = _; omega) hs H x y
    -- the induction hypothesis
    have hinj' : Function.Injective (factor ι q hιq).f := by
      intro k k' hkk
      apply hinj; apply Fin.ext
      have h1 := congrArg Fin.val hkk
      change (if (ι.f k).val < q.val then (ι.f k).val else (ι.f k).val - 1) =
        (if (ι.f k').val < q.val then (ι.f k').val else (ι.f k').val - 1) at h1
      have hne2 := fun k => (show (ι.f k).val ≠ q.val from fun h => hιq k (Fin.ext h))
      have := hne2 k; have := hne2 k'
      split_ifs at h1 <;> omega
    have himg' : ∀ p : Fin (delW w q).n, (delW w q).s p = true →
        p ∈ Set.range (factor ι q hιq).f := by
      intro p hp
      obtain ⟨k, hk⟩ := himg _ hp
      refine ⟨k, Fin.ext ?_⟩
      have h1 := congrArg Fin.val hk
      change (ι.f k).val = (if p.val < q.val then p.val else p.val + 1) at h1
      change (if (ι.f k).val < q.val then (ι.f k).val else (ι.f k).val - 1) = p.val
      split_ifs at h1 ⊢ <;> omega
    have hι' := ih (delW w q) (factor ι q hιq) (by rw [show (delW w q).n = w.n - 1 from rfl, Nat.sub_right_comm, hn, Nat.add_sub_cancel])
      hinj' himg' x y
    have e : Bm ι = Bm (factor ι q hιq) ≫ (BIns (delIns w q)).map := by
      rw [← Bm_ins]
      exact (congrArg Bf.map (factor_comp ι q hιq)).symm.trans (Bf.map_comp _ _)
    rw [e, Functor.map_comp]
    exact hι'.comp ((weak_insF_iffU J x y).1 hwin)
end Induction

/-- **`ξ` is objectwise weak.** -/
theorem weak_xi_appU {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]
    (H : ∀ (i j : ℕ) (x y : C), SSetW.IsWeakEquivalence ((A W x y).map (insIns i j).map))
    (x y : C) (w : SWordCat) : SSetW.IsWeakEquivalence ((xi W x y).app w) :=
  weak_xiU H (Aw w) (fun _ => rfl) _ w (incA w) rfl (incA_injective w) (range_incA w) x y

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative] (x y : C)

/-! ### The colimit of `E` -/

/-- **The cocone `E ⟶ λ(- + -)`**: compose every positive run into the single positive column. -/
noncomputable def coconeEU : Cocone (Ed W x y) where
  pt := (A W x y).obj (Bw plus)
  ι :=
    { app := fun w => (A W x y).map (Bm (cW w))
      naturality := fun w w' α => by
        change (A W x y).map (Bm (Am α)) ≫ (A W x y).map (Bm (cW w')) =
          (A W x y).map (Bm (cW w)) ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp]
        congr 1
        exact (Bf.map_comp _ _).symm.trans (congrArg Bf.map (hom_plus_ext _ _)) }

lemma npos_plus : npos plus = 1 := by
  show (Finset.univ.filter fun _ : Fin 1 => true = true).card = 1
  simp

instance isIso_coconeE_plusU : IsIso ((coconeEU W x y).ι.app plus) := by
  have hinj : Function.Injective (cW plus).f := fun a b _ => Fin.ext (by
    have ha := a.isLt; have hb := b.isLt
    change a.val < npos plus at ha; change b.val < npos plus at hb
    rw [npos_plus] at ha hb; omega)
  have h0 := isIso_of_bijective (cW plus) (bijective_of_card _ hinj npos_plus)
  have h1 : IsIso (Bf.map (cW plus)) := Functor.map_isIso _ _
  exact Functor.map_isIso (A W x y) (Bf.map (cW plus))

instance isIso_Ed_incAU (w : SWordCat) : IsIso ((Ed W x y).map (incA w)) := by
  have h0 := isIso_of_bijective (Am (incA w))
    (bijective_of_card _ (Am_injective _ (incA_injective w)) (npos_Aw w))
  have h1 : IsIso (Bf.map (Am (incA w))) := Functor.map_isIso _ _
  exact Functor.map_isIso (A W x y) (Bf.map (Am (incA w)))

/-- **`colim E ≅ λ(- + -)`.** -/
noncomputable def coconeE_isColimitU : IsColimit (coconeEU W x y) where
  desc s := inv ((coconeEU W x y).ι.app plus) ≫ s.ι.app plus
  fac s w := by
    rw [← cancel_epi ((Ed W x y).map (incA w))]
    rw [← Category.assoc, (coconeEU W x y).w (incA w), s.w (incA w),
      ← (coconeEU W x y).w (toPlus (Aw w) fun _ => rfl), Category.assoc,
      IsIso.hom_inv_id_assoc, s.w]
  uniq s m hm := by
    rw [← hm plus, IsIso.inv_hom_id_assoc]

/-! ### The main theorem -/

lemma weak_normMap_congrU {s₁ s₂ : SWord} (h : s₁ = s₂)
    (hw : SSetW.IsWeakEquivalence (normMap W s₁ x y)) :
    SSetW.IsWeakEquivalence (normMap W s₂ x y) := by
  subst h; exact hw

lemma Bw_plusU : Bw plus = mpm 1 :=
  sw_ext rfl fun k h1 h2 => by
    change (if h : 0 < k ∧ k ≤ 1 then true else false) = decide (k ≠ 0 ∧ k ≠ 1 + 1)
    change k < 3 at h1
    by_cases hk : 0 < k ∧ k ≤ 1
    · rw [dite_eq_left hk]; symm; rw [decide_eq_true_iff]; omega
    · rw [dite_eq_right hk]; symm; rw [decide_eq_false_iff_not]; omega

/-- If every actual
backward-identity insertion `NZ_{-+^{i+j}-}(a, b) → NZ_{-+^i-+^j-}(a, b)` is weak, then the actual
normalization map `NZ_{-+-}(C, W; x, y) → H(C, W)(x, y)` is weak. -/
theorem two_sided_word_calculus_actual_normalized_reduction_univ2
    (H : ∀ (i j : ℕ) (a b : C),
      SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A W a b).map (insIns i j).map)) :
    SSetW.IsWeakEquivalence (normMap W (mpm 1) x y) := by
  refine weak_normMap_congrU W x y Bw_plusU ?_
  -- `colim ξ` is weak
  have hcol : SSetW.IsWeakEquivalence (colimMap (xi W x y)) :=
    ReducedSuspensionCWStructure.SignedWord.isWeakEquivalence_colimMap_of_isProper (isProper_Ed W x y)
      (isProper_Dp W x y) (xi W x y) (weak_xi_appU W H x y)
  let e := (coconeE_isColimitU W x y).coconePointUniqueUpToIso (colimit.isColimit (Ed W x y))
  have he : (coconeEU W x y).ι.app plus ≫ e.hom = colimit.ι (Ed W x y) plus :=
    (coconeE_isColimitU W x y).comp_coconePointUniqueUpToIso_hom _ plus
  have hj : SSetW.IsWeakEquivalence ((e.hom ≫ colimMap (xi W x y)) ≫ cK W x y) :=
    ((SSetW.isWeakEquivalence_of_isIso e.hom).comp hcol).comp (weak_cK W x y)
  have h1 : (coconeEU W x y).ι.app plus = (xi W x y).app plus := by
    change (A W x y).map (Bm (cW plus)) = (A W x y).map (Bm (incA plus))
    rw [hom_plus_ext (cW plus) (incA plus)]
  have key : (e.hom ≫ colimMap (xi W x y)) ≫ cK W x y = normMap W (Bw plus) x y := by
    refine (cancel_epi ((coconeEU W x y).ι.app plus)).1 ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cK W x y) (Category.assoc _ _ _).symm).trans
      ((congrArg (fun t => (t ≫ colimMap (xi W x y)) ≫ cK W x y) he).trans
      ((congrArg (· ≫ cK W x y) (ι_colimMap (xi W x y) plus)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((xi W x y).app plus ≫ ·) (ι_cK W x y plus)).trans
      (congrArg (· ≫ (normCocone W x y).ι.app (Bw plus)) h1.symm))))))
  rw [← key]; exact hj

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.NRU

module

public import StableAdams.CategoryTheory.Monoidal.Braided.ShuffleCoherence
import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Canonical permutation isomorphisms between ordered tensors

In a symmetric monoidal category `C`, for a family `X : ι → C` and two orderings `l ~ l'` of the same
duplicate-free index list:

* `exists_word_of_perm`: every permutation of a list is realized by a word of adjacent transpositions;
* `act_range_eq_of_nodup`: on a duplicate-free list, two words with the same effect induce the same
  permutation of positions;
* **`permMap X h : tensorFam X l ⟶ tensorFam X l'`**, the canonical permutation arrow (the shuffle of any
  realizing word), independent of the word by the supplied shuffle coherence (`permMap_eq`);
* `permMap_refl`, **`permMap_trans`**, `permMap_comp_symm`: identities, composition and inverses, so
  `permIso X h` is an isomorphism; **`permMap_natural`**: naturality in component arrows.
-/

open CategoryTheory MonoidalCategory

universe v u w

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

section Words

variable {α : Type w}

/-- **Every permutation is realized by adjacent transpositions.** -/
theorem exists_word_of_perm [DecidableEq α] : ∀ {l l' : List α}, l.Perm l' → ∃ w : List ℕ, act w l = l'
  | [], l', h => ⟨[], by rw [List.Perm.nil_eq h]; rfl⟩
  | a :: M, l', h => by
    have ha : a ∈ l' := h.subset (List.mem_cons_self ..)
    have hp : l'.idxOf a < l'.length := List.idxOf_lt_length_iff.2 ha
    have hl' : (l'.eraseIdx (l'.idxOf a)).insertIdx (l'.idxOf a) a = l' := by
      have := List.insertIdx_eraseIdx_getElem hp
      rwa [List.getElem_idxOf hp] at this
    have hlen : l'.idxOf a ≤ (l'.eraseIdx (l'.idxOf a)).length := by
      rw [List.length_eraseIdx_of_lt hp]; omega
    have hM : M.Perm (l'.eraseIdx (l'.idxOf a)) := by
      have h3 : l'.Perm (a :: l'.eraseIdx (l'.idxOf a)) := by
        have := List.perm_insertIdx a (l'.eraseIdx (l'.idxOf a)) hlen
        rwa [hl'] at this
      exact (h.trans h3).cons_inv
    obtain ⟨w, hw⟩ := exists_word_of_perm hM
    refine ⟨w.map (· + 1) ++ List.range (l'.idxOf a), ?_⟩
    rw [act_append, act_shift_cons, hw, act_range_cons _ a _ hlen, hl']

lemma map_idxOf_eq_range [DecidableEq α] {l : List α} (hl : l.Nodup) :
    l.map (fun a => l.idxOf a) = List.range l.length :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp only [List.getElem_map, List.getElem_range]
    exact hl.idxOf_getElem i (by simpa using h1)

/-- **On a duplicate-free list, the effect of a word determines its permutation of positions.** -/
theorem act_range_eq_of_nodup [DecidableEq α] {l : List α} (hl : l.Nodup) {w w' : List ℕ}
    (h : act w l = act w' l) :
    act w (List.range l.length) = act w' (List.range l.length) := by
  rw [← map_idxOf_eq_range hl, act_map, act_map, h]

end Words

section Perm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} [DecidableEq ι] (X : ι → C)

/-- A chosen realizing word. -/
def permWord {l l' : List ι} (h : l.Perm l') : List ℕ := Classical.choose (exists_word_of_perm h)

lemma act_permWord {l l' : List ι} (h : l.Perm l') : act (permWord h) l = l' :=
  Classical.choose_spec (exists_word_of_perm h)

/-- **The canonical permutation arrow** `tensorFam X l ⟶ tensorFam X l'`. -/
def permMap {l l' : List ι} (h : l.Perm l') : tensorFam X l ⟶ tensorFam X l' :=
  wordFam X (permWord h) l ≫ eqToHom (congrArg (tensorFam X) (act_permWord h))

/-- **Independence of the realizing word.** -/
theorem permMap_eq {l l' : List ι} (hl : l.Nodup) (h : l.Perm l') (w : List ℕ) (hw : act w l = l') :
    permMap X h = wordFam X w l ≫ eqToHom (congrArg (tensorFam X) hw) := by
  obtain ⟨e, he⟩ := wordFam_eq_of_act_range_eq (X := X) l
    (act_range_eq_of_nodup hl ((act_permWord h).trans hw.symm))
  rw [permMap, ← he, Category.assoc, eqToHom_trans]

lemma permMap_refl {l : List ι} (hl : l.Nodup) : permMap X (List.Perm.refl l) = 𝟙 _ :=
  (permMap_eq X hl _ [] rfl).trans (by simp [wordFam])

/-- **Composition of permutation arrows.** -/
theorem permMap_trans {l l' l'' : List ι} (hl : l.Nodup) (h₁ : l.Perm l') (h₂ : l'.Perm l'') :
    permMap X h₁ ≫ permMap X h₂ = permMap X (h₁.trans h₂) := by
  obtain ⟨w₁, hw₁⟩ := exists_word_of_perm h₁
  subst hw₁
  obtain ⟨w₂, hw₂⟩ := exists_word_of_perm h₂
  subst hw₂
  have hl' : (act w₁ l).Nodup := h₁.nodup_iff.1 hl
  rw [permMap_eq X hl h₁ w₁ rfl, permMap_eq X hl' h₂ w₂ rfl,
    permMap_eq X hl (h₁.trans h₂) (w₁ ++ w₂) (act_append _ _ _)]
  obtain ⟨e, he⟩ := Out.eqToHom_of_eq (wordFam_append X w₁ w₂ l)
  simp only [eqToHom_refl, Category.comp_id]
  exact he.symm

lemma permMap_comp_symm {l l' : List ι} (hl : l.Nodup) (h : l.Perm l') :
    permMap X h ≫ permMap X h.symm = 𝟙 _ := by
  rw [permMap_trans X hl, permMap_refl X hl]

/-- **The canonical permutation isomorphism.** -/
def permIso {l l' : List ι} (hl : l.Nodup) (h : l.Perm l') : tensorFam X l ≅ tensorFam X l' where
  hom := permMap X h
  inv := permMap X h.symm
  hom_inv_id := permMap_comp_symm X hl h
  inv_hom_id := permMap_comp_symm X (h.nodup_iff.1 hl) h.symm

variable {X} {Y : ι → C}

omit [SymmetricCategory C] [DecidableEq ι] in
lemma mapFam_eqToHom (φ : ∀ k, X k ⟶ Y k) {a b : List ι} (e : a = b) :
    mapFam φ a ≫ eqToHom (congrArg (tensorFam Y) e) = eqToHom (congrArg (tensorFam X) e) ≫ mapFam φ b := by
  subst e
  simp

/-- **Permutation arrows are natural in component arrows.** -/
theorem permMap_natural (φ : ∀ k, X k ⟶ Y k) {l l' : List ι} (h : l.Perm l') :
    mapFam φ l ≫ permMap Y h = permMap X h ≫ mapFam φ l' := by
  rw [permMap, permMap, ← Category.assoc, mapFam_comp_wordFam, Category.assoc,
    mapFam_eqToHom φ (act_permWord h), Category.assoc]

end Perm

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

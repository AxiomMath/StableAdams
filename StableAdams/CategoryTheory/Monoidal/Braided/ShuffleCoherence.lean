module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import StableAdams.GroupTheory.Perm.TranspositionWord
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Coherence of ordered shuffles in a symmetric monoidal category

For a family `X : ι → C` and an index list `l`, `tensorFam X l` is the right-nested ordered
tensor of the `X k`. The adjacent symmetry `swapFam X i l` interchanges positions `i, i+1`
and `wordFam X w l` composes these along a word `w`. The main theorem
`wordFam_eq_of_act_range_eq` states that two words inducing the same permutation of the
positions give the same arrow; `mapFam_comp_wordFam` is naturality in component arrows.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification.Shuffle

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} (X : ι → C)

/-- The ordered tensor `X k₁ ⊗ (X k₂ ⊗ (⋯ ⊗ 𝟙_))`. -/
@[reducible] def tensorFam : List ι → C
  | [] => 𝟙_ C
  | k :: l => X k ⊗ tensorFam l

omit [SymmetricCategory C] in
@[simp] lemma tensorFam_nil : tensorFam X [] = 𝟙_ C := rfl
omit [SymmetricCategory C] in
@[simp] lemma tensorFam_cons (k : ι) (l : List ι) :
    tensorFam X (k :: l) = X k ⊗ tensorFam X l := rfl

/-- The adjacent symmetry at positions `i, i+1` (identity if out of range). -/
def swapFam : (i : ℕ) → (l : List ι) → (tensorFam X l ⟶ tensorFam X (swapAt i l))
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | 0, a :: b :: l =>
      (α_ (X a) (X b) (tensorFam X l)).inv ≫ (β_ (X a) (X b)).hom ▷ tensorFam X l ≫
        (α_ (X b) (X a) (tensorFam X l)).hom
  | _ + 1, [] => 𝟙 _
  | i + 1, a :: l => X a ◁ swapFam i l

/-- The composite of adjacent symmetries along a word, letters applied left to right. -/
def wordFam : (w : List ℕ) → (l : List ι) → (tensorFam X l ⟶ tensorFam X (act w l))
  | [], _ => 𝟙 _
  | i :: w, l => swapFam X i l ≫ wordFam w (swapAt i l)

/-! ### Arrows up to transport of the target -/

/-- An arrow out of `tensorFam X l`, packaged with its target index list. -/
abbrev Out (l : List ι) : Type _ := Σ m : List ι, (tensorFam X l ⟶ tensorFam X m)

variable {X}

omit [SymmetricCategory C] in
lemma Out.pre {l l' : List ι} (g : tensorFam X l ⟶ tensorFam X l') {x y : Out X l'}
    (h : x = y) : (⟨x.1, g ≫ x.2⟩ : Out X l) = ⟨y.1, g ≫ y.2⟩ := by subst h; rfl

omit [SymmetricCategory C] in
lemma Out.post {l : List ι} (F : List ι → List ι) (k : ∀ m, tensorFam X m ⟶ tensorFam X (F m))
    {x y : Out X l} (h : x = y) :
    (⟨F x.1, x.2 ≫ k x.1⟩ : Out X l) = ⟨F y.1, y.2 ≫ k y.1⟩ := by subst h; rfl

omit [SymmetricCategory C] in
lemma Out.whisker (a : ι) {l : List ι} {x y : Out X l} (h : x = y) :
    (⟨a :: x.1, X a ◁ x.2⟩ : Out X (a :: l)) = ⟨a :: y.1, X a ◁ y.2⟩ := by subst h; rfl

omit [SymmetricCategory C] in
lemma Out.eqToHom_of_eq {l : List ι} {x y : Out X l} (h : x = y) :
    ∃ e : x.1 = y.1, x.2 ≫ eqToHom (congrArg (tensorFam X) e) = y.2 := by
  subst h; exact ⟨rfl, by simp⟩

variable (X)

lemma wordFam_append : ∀ (u v : List ℕ) (l : List ι),
    (⟨_, wordFam X (u ++ v) l⟩ : Out X l) = ⟨_, wordFam X u l ≫ wordFam X v (act u l)⟩
  | [], v, l => by simp [wordFam]
  | i :: u, v, l => by
    have := Out.pre (swapFam X i l) (wordFam_append u v (swapAt i l))
    simpa [wordFam] using this

/-! ### The Coxeter relations for arrows -/

lemma swapFam_of_le : ∀ (i : ℕ) (l : List ι), l.length ≤ i + 1 →
    (⟨_, swapFam X i l⟩ : Out X l) = ⟨l, 𝟙 _⟩
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | i + 1, a :: l, h => by
    have := Out.whisker a (swapFam_of_le i l (by simpa using h))
    simpa [swapFam] using this

lemma swapFam_sq : ∀ (i : ℕ) (l : List ι),
    (⟨_, swapFam X i l ≫ swapFam X i (swapAt i l)⟩ : Out X l) = ⟨l, 𝟙 _⟩
  | 0, [] => by simp [swapAt, swapFam]
  | 0, [_] => by simp [swapAt, swapFam]
  | 0, a :: b :: l => by
    refine congrArg (Sigma.mk _) ?_
    change _ = 𝟙 (X a ⊗ (X b ⊗ tensorFam X l))
    simp only [swapAt, swapFam, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry]
    simp
  | _ + 1, [] => by simp [swapAt, swapFam]
  | i + 1, a :: l => by
    have := Out.whisker a (swapFam_sq i l)
    simpa [swapFam] using this

lemma swapFam_comm : ∀ (i j : ℕ) (l : List ι), i + 2 ≤ j →
    (⟨_, swapFam X i l ≫ swapFam X j (swapAt i l)⟩ : Out X l) =
      ⟨_, swapFam X j l ≫ swapFam X i (swapAt j l)⟩
  | 0, j, [], _ => by
    rw [Out.pre _ (swapFam_of_le X j _ (by simp)), Out.post _ _ (swapFam_of_le X j [] (by simp))]; rfl
  | 0, j, [a], _ => by
    rw [Out.pre _ (swapFam_of_le X j _ (by simp)), Out.post _ _ (swapFam_of_le X j [a] (by simp))]; rfl
  | 0, j + 2, a :: b :: l, _ => by
    refine congrArg (Sigma.mk _) ?_
    simp only [swapAt, swapFam]
    simp only [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  | i + 1, j + 1, [], _ => by simp [swapAt, swapFam]
  | i + 1, j + 1, a :: l, h => by
    have := Out.whisker a (swapFam_comm i j l (by omega))
    simpa [swapFam] using this

lemma swapFam_braid : ∀ (i : ℕ) (l : List ι), i + 3 ≤ l.length →
    (⟨_, swapFam X i l ≫ swapFam X (i + 1) (swapAt i l) ≫
        swapFam X i (swapAt (i + 1) (swapAt i l))⟩ : Out X l) =
      ⟨_, swapFam X (i + 1) l ≫ swapFam X i (swapAt (i + 1) l) ≫
        swapFam X (i + 1) (swapAt i (swapAt (i + 1) l))⟩
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | 0, [_, _], h => by simp at h
  | 0, a :: b :: c :: l, _ => by
    refine congrArg (Sigma.mk _) ?_
    simp only [swapAt, swapFam]
    have h := congrArg (· ▷ tensorFam X l) (BraidedCategory.yang_baxter' (X a) (X b) (X c))
    calc _ = 𝟙 _ ⊗≫ ((β_ (X a) (X b)).hom ▷ X c ⊗≫ X b ◁ (β_ (X a) (X c)).hom ⊗≫
            (β_ (X b) (X c)).hom ▷ X a) ▷ tensorFam X l ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (X a ◁ (β_ (X b) (X c)).hom ⊗≫ (β_ (X a) (X c)).hom ▷ X b ⊗≫
            X c ◁ (β_ (X a) (X b)).hom) ⊗≫ 𝟙 _) ▷ tensorFam X l ⊗≫ 𝟙 _ := by rw [h]
      _ = _ := by monoidal
  | _ + 1, [], h => by simp at h
  | i + 1, a :: l, h => by
    have := Out.whisker a (swapFam_braid i l (by simpa using h))
    simpa [swapFam] using this

/-- Equivalent words give the same arrow on index lists of length `n`. -/
theorem WordEq.wordFam_eq {n : ℕ} {u v : List ℕ} (h : WordEq n u v) (l : List ι)
    (hl : l.length = n) : (⟨_, wordFam X u l⟩ : Out X l) = ⟨_, wordFam X v l⟩ := by
  induction h generalizing l with
  | refl => rfl
  | symm _ ih => exact (ih l hl).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ l hl).trans (ih₂ l hl)
  | @append u u' v v' hu _ ih₁ ih₂ =>
    rw [wordFam_append, wordFam_append]
    exact (Out.post (act v) (wordFam X v) (ih₁ l hl)).trans
      (Out.pre (wordFam X u' l) (ih₂ (act u' l) (by simp [hl])))
  | triv i h =>
    simpa [wordFam] using swapFam_of_le X i l (hl ▸ h)
  | sq i => simpa [wordFam] using swapFam_sq X i l
  | comm i j h => simpa [wordFam] using swapFam_comm X i j l h
  | braid i h => simpa [wordFam] using swapFam_braid X i l (hl ▸ h)

/-- **Shuffle coherence.** Two words of adjacent symmetries inducing the same permutation of
the positions of `l` give the same arrow between the ordered tensors (after identifying the
equal target lists). -/
theorem wordFam_eq_of_act_range_eq (l : List ι) {w w' : List ℕ}
    (h : act w (List.range l.length) = act w' (List.range l.length)) :
    ∃ e : act w l = act w' l,
      wordFam X w l ≫ eqToHom (congrArg (tensorFam X) e) = wordFam X w' l :=
  Out.eqToHom_of_eq ((wordEq_of_act_range_eq h).wordFam_eq X l rfl)

/-! ### Naturality in component arrows -/

variable {X} {Y : ι → C}

/-- The ordered tensor of a family of arrows. -/
def mapFam (φ : ∀ k, X k ⟶ Y k) : (l : List ι) → (tensorFam X l ⟶ tensorFam Y l)
  | [] => 𝟙 _
  | k :: l => φ k ⊗ₘ mapFam φ l

lemma mapFam_comp_swapFam (φ : ∀ k, X k ⟶ Y k) : ∀ (i : ℕ) (l : List ι),
    mapFam φ l ≫ swapFam Y i l = swapFam X i l ≫ mapFam φ (swapAt i l)
  | 0, [] => by simp [swapAt, swapFam, mapFam]
  | 0, [_] => by simp [swapAt, swapFam, mapFam]
  | 0, a :: b :: l => by
    simp only [swapAt, swapFam, mapFam]
    rw [associator_inv_naturality_assoc, Category.assoc, Category.assoc, ← associator_naturality,
      ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality]
    simp
  | _ + 1, [] => by simp [swapAt, swapFam, mapFam]
  | i + 1, a :: l => by
    simp only [swapAt, swapFam, mapFam]
    rw [tensorHom_def, tensorHom_def, Category.assoc, ← whiskerLeft_comp,
      mapFam_comp_swapFam φ i l, whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
      whisker_exchange]

/-- Shuffles are natural in arbitrary component arrows. -/
theorem mapFam_comp_wordFam (φ : ∀ k, X k ⟶ Y k) : ∀ (w : List ℕ) (l : List ι),
    mapFam φ l ≫ wordFam Y w l = wordFam X w l ≫ mapFam φ (act w l)
  | [], l => by simp [wordFam]
  | i :: w, l => by
    simp only [wordFam, act_cons]
    rw [← Category.assoc, mapFam_comp_swapFam, Category.assoc, mapFam_comp_wordFam φ w,
      Category.assoc]

end StableAdams.SectionedFibrationClassification.Shuffle

module

public import StableAdams.CategoryTheory.Monoidal.Braided.ShuffleCoherence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Concatenation of ordered tensors and block symmetries

In a symmetric monoidal category, for a family `X : ι → C`:

* **`appIso X a b : tensorFam X (a ++ b) ≅ tensorFam X a ⊗ tensorFam X b`**, the concatenation
  isomorphism (unitor and associators), natural in component arrows (`appIso_natural`);
* `wordFam_shift`: a shifted word acts behind the first factor;
* **`moveFront`**: moving one factor past a block is, through the concatenation isomorphisms, the
  braiding of that factor with the block;
* `appIso_nil_right`: the right unit case is the right unitor;
* **`blockSwap`**: the block symmetry `β_{|a|,|b|}` conjugated by the concatenation isomorphisms is the
  flat shuffle `wordFam X (blockW |a| |b|) (a ++ b)`, so every block permutation is a flat word and the
  supplied shuffle coherence applies to it.
-/

open CategoryTheory MonoidalCategory

universe v u w

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} (X : ι → C)

/-- **The concatenation isomorphism** `|a ++ b| ≅ |a| ⊗ |b|`. -/
def appIso : (a b : List ι) → (tensorFam X (a ++ b) ≅ tensorFam X a ⊗ tensorFam X b)
  | [], b => (λ_ (tensorFam X b)).symm
  | k :: a, b => whiskerLeftIso (X k) (appIso a b) ≪≫ (α_ (X k) (tensorFam X a) (tensorFam X b)).symm

omit [SymmetricCategory C] in
variable {X} in
/-- **The concatenation isomorphism is natural.** -/
theorem appIso_natural {Y : ι → C} (φ : ∀ k, X k ⟶ Y k) : ∀ (a b : List ι),
    mapFam φ (a ++ b) ≫ (appIso Y a b).hom = (appIso X a b).hom ≫ (mapFam φ a ⊗ₘ mapFam φ b)
  | [], b => by
    simp only [appIso, List.nil_append, Iso.symm_hom, mapFam]
    rw [leftUnitor_inv_naturality, MonoidalCategory.id_tensorHom]
  | k :: a, b => by
    simp only [appIso, List.cons_append, mapFam, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, appIso_natural φ a b,
      MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc]
    rw [← Category.assoc (φ k ▷ _), ← tensorHom_def, associator_inv_naturality]

/-- **Shifted words act behind the first factor.** -/
theorem wordFam_shift (k : ι) : ∀ (w : List ℕ) (L : List ι),
    wordFam X (w.map (· + 1)) (k :: L) =
      (X k ◁ wordFam X w L) ≫ eqToHom (congrArg (tensorFam X) (act_shift_cons w k L).symm)
  | [], L => by
    change 𝟙 _ = (X k ◁ 𝟙 _) ≫ _
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (eqToHom_refl _ _).symm
  | i :: w, L => by
    change (X k ◁ swapFam X i L) ≫ wordFam X (w.map (· + 1)) (k :: swapAt i L) = _
    rw [wordFam_shift k w (swapAt i L), ← Category.assoc, ← whiskerLeft_comp]
    rfl

/-- The word moving the first factor past `n` factors. -/
def mvW (n : ℕ) : List ℕ := Nat.rec (motive := fun _ => List ℕ) [] (fun _ w => 0 :: w.map (· + 1)) n

omit [MonoidalCategory C] [SymmetricCategory C] in
lemma act_mvW {α : Type*} (x : α) : ∀ (b c : List α), act (mvW b.length) (x :: (b ++ c)) = b ++ x :: c
  | [], c => rfl
  | y :: b, c => by
    change act ((mvW b.length).map (· + 1)) (y :: x :: (b ++ c)) = y :: (b ++ x :: c)
    rw [act_shift_cons, act_mvW x b c]

omit [SymmetricCategory C] in
lemma whiskerLeft_eqToHom' (Z : C) {A B : C} (h : A = B) :
    Z ◁ eqToHom h = eqToHom (congrArg (Z ⊗ ·) h) := by
  subst h
  simp

/-- **Moving one factor past a block is the braiding.** -/
theorem moveFront (x : ι) : ∀ (b c : List ι),
    wordFam X (mvW b.length) (x :: (b ++ c)) ≫ eqToHom (congrArg (tensorFam X) (act_mvW x b c)) ≫
        (appIso X b (x :: c)).hom =
      (X x ◁ (appIso X b c).hom) ≫ (α_ (X x) (tensorFam X b) (tensorFam X c)).inv ≫
        ((β_ (X x) (tensorFam X b)).hom ▷ tensorFam X c) ≫ (α_ (tensorFam X b) (X x) (tensorFam X c)).hom
  | [], c => by
    have e : eqToHom (congrArg (tensorFam X) (act_mvW x [] c)) = 𝟙 (tensorFam X (x :: c)) := eqToHom_refl _ _
    rw [e]
    change 𝟙 _ ≫ 𝟙 _ ≫ (λ_ _).inv = _
    rw [show (β_ (X x) (tensorFam X [])).hom = (ρ_ (X x)).hom ≫ (λ_ (X x)).inv from by
      rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    change _ = (X x ◁ (λ_ (tensorFam X c)).inv) ≫ _
    monoidal
  | y :: b, c => by
    change (((α_ (X x) (X y) (tensorFam X (b ++ c))).inv ≫ ((β_ (X x) (X y)).hom ▷ tensorFam X (b ++ c)) ≫
        (α_ (X y) (X x) (tensorFam X (b ++ c))).hom) ≫
        wordFam X ((mvW b.length).map (· + 1)) (y :: x :: (b ++ c))) ≫
      eqToHom (congrArg (tensorFam X) (act_mvW x (y :: b) c)) ≫
        ((X y ◁ (appIso X b (x :: c)).hom) ≫ (α_ (X y) (tensorFam X b) (tensorFam X (x :: c))).inv) = _
    rw [wordFam_shift X y (mvW b.length) (x :: (b ++ c))]
    have key : eqToHom (congrArg (tensorFam X) (act_shift_cons (mvW b.length) y (x :: (b ++ c))).symm) ≫
        eqToHom (congrArg (tensorFam X) (act_mvW x (y :: b) c)) =
        X y ◁ eqToHom (congrArg (tensorFam X) (act_mvW x b c)) := by
      rw [eqToHom_trans, whiskerLeft_eqToHom']
    simp only [Category.assoc]
    rw [reassoc_of% key, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc (wordFam X (mvW b.length) (x :: (b ++ c))), moveFront x b c]
    change _ = (X x ◁ ((X y ◁ (appIso X b c).hom) ≫ (α_ (X y) (tensorFam X b) (tensorFam X c)).inv)) ≫ _
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
    monoidal

/-- The word moving a block of `m` factors past `n` factors. -/
def blockW (m n : ℕ) : List ℕ := Nat.rec (motive := fun _ => List ℕ) [] (fun _ w => w.map (· + 1) ++ mvW n) m

omit [MonoidalCategory C] [SymmetricCategory C] in
lemma act_blockW {α : Type*} : ∀ (a b : List α), act (blockW a.length b.length) (a ++ b) = b ++ a
  | [], b => by simp [blockW]
  | x :: a, b => by
    change act ((blockW a.length b.length).map (· + 1) ++ mvW b.length) (x :: (a ++ b)) = b ++ x :: a
    rw [act_append, act_shift_cons, act_blockW a b, act_mvW]

lemma wordFam_congr (w : List ℕ) {l l' : List ι} (h : l = l') :
    wordFam X w l = eqToHom (congrArg (tensorFam X) h) ≫ wordFam X w l' ≫
      eqToHom (congrArg (tensorFam X) (congrArg (act w) h).symm) := by
  subst h
  simp

omit [SymmetricCategory C] in
/-- **The right unit case of concatenation.** -/
lemma appIso_nil_right : ∀ b : List ι,
    eqToHom (congrArg (tensorFam X) (List.append_nil b).symm) ≫ (appIso X b []).hom = (ρ_ (tensorFam X b)).inv
  | [] => by
    simp only [eqToHom_refl, Category.id_comp]
    change (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv
    monoidal
  | k :: b => by
    have e : eqToHom (congrArg (tensorFam X) (List.append_nil (k :: b)).symm) =
        X k ◁ eqToHom (congrArg (tensorFam X) (List.append_nil b).symm) := by
      rw [whiskerLeft_eqToHom']
    rw [e]
    change _ ≫ ((X k ◁ (appIso X b []).hom) ≫ (α_ (X k) (tensorFam X b) (tensorFam X [])).inv) = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, appIso_nil_right b]
    monoidal

/-- **The block symmetry is a flat shuffle**: through the concatenation isomorphisms, the braiding of
the blocks `a` and `b` is the shuffle `wordFam X (blockW |a| |b|) (a ++ b)`. -/
theorem blockSwap : ∀ (a b : List ι),
    wordFam X (blockW a.length b.length) (a ++ b) ≫ eqToHom (congrArg (tensorFam X) (act_blockW a b)) ≫
        (appIso X b a).hom =
      (appIso X a b).hom ≫ (β_ (tensorFam X a) (tensorFam X b)).hom
  | [], b => by
    change 𝟙 _ ≫ eqToHom (congrArg (tensorFam X) (act_blockW [] b)) ≫ (appIso X b []).hom =
      (λ_ (tensorFam X b)).inv ≫ _
    rw [Category.id_comp]
    erw [appIso_nil_right X b]
    have hb : (β_ (tensorFam X []) (tensorFam X b)).hom = (λ_ (tensorFam X b)).hom ≫ (ρ_ (tensorFam X b)).inv := by
      rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hb, Iso.inv_hom_id_assoc]
  | x :: a, b => by
    change wordFam X ((blockW a.length b.length).map (· + 1) ++ mvW b.length) (x :: (a ++ b)) ≫
        eqToHom (congrArg (tensorFam X) (act_blockW (x :: a) b)) ≫ (appIso X b (x :: a)).hom =
      ((X x ◁ (appIso X a b).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X b)).inv) ≫
        (β_ (X x ⊗ tensorFam X a) (tensorFam X b)).hom
    obtain ⟨e1, he1⟩ := Out.eqToHom_of_eq
      (wordFam_append X ((blockW a.length b.length).map (· + 1)) (mvW b.length) (x :: (a ++ b)))
    dsimp only at he1
    have h1 : wordFam X ((blockW a.length b.length).map (· + 1) ++ mvW b.length) (x :: (a ++ b)) =
        (wordFam X ((blockW a.length b.length).map (· + 1)) (x :: (a ++ b)) ≫
          wordFam X (mvW b.length) (act ((blockW a.length b.length).map (· + 1)) (x :: (a ++ b)))) ≫
          eqToHom (congrArg (tensorFam X) e1).symm := by
      rw [← he1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hl : act ((blockW a.length b.length).map (· + 1)) (x :: (a ++ b)) = x :: (b ++ a) := by
      rw [act_shift_cons, act_blockW]
    rw [h1, wordFam_shift X x (blockW a.length b.length) (a ++ b), wordFam_congr X (mvW b.length) hl]
    have key : eqToHom (congrArg (tensorFam X) (act_shift_cons (blockW a.length b.length) x (a ++ b)).symm) ≫
        eqToHom (congrArg (tensorFam X) hl) = X x ◁ eqToHom (congrArg (tensorFam X) (act_blockW a b)) := by
      rw [eqToHom_trans, whiskerLeft_eqToHom']
    simp only [Category.assoc]
    rw [reassoc_of% key, eqToHom_trans_assoc, eqToHom_trans_assoc]
    erw [moveFront X x b a]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc (wordFam X (blockW a.length b.length) (a ++ b)), blockSwap a b,
      BraidedCategory.braiding_tensor_left_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

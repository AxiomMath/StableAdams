module

public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.Concatenation
public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIso
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Block tensors and block permutations

In a symmetric monoidal category, for a family `X : ι → C` and blocks `B : κ → List ι`:

* `wordFam_append'`: shuffles compose along concatenated words;
* `wordFam_shW`: a word shifted past a prefix `a` acts, through `appIso`, behind `T a`;
* **`blockSwap3`**: the block symmetry of two blocks followed by a fixed suffix;
* **`flatIso X B J : T X (J.flatMap B) ≅ T (blkT X B) J`**, the flattening of a tensor of block tensors;
* **`wordFam_flat`**: every block-level shuffle is, through `flatIso`, a flat shuffle (`flW`);
* **`permMap_flat`**: on duplicate-free flattenings, the block-level permutation isomorphism is the flat
  permutation isomorphism;
* `blockMap φ J : T X (J.flatMap B) ⟶ T Y (J.flatMap B')`, the tensor of block maps, functorial
  (`blockMap_comp`, `blockMap_id`), and **`blockMap_perm`**: block maps commute with permutations of
  the blocks.
-/

open CategoryTheory MonoidalCategory

universe v u w w' w''

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

/-! ### Words -/

section Words

variable {α : Type*}

/-- A word shifted past a prefix `a`. -/
def shW : List α → List ℕ → List ℕ
  | [], w => w
  | _ :: a, w => (shW a w).map (· + 1)

lemma act_shW (w : List ℕ) : ∀ (a L : List α), act (shW a w) (a ++ L) = a ++ act w L
  | [], _ => rfl
  | x :: a, L => by
    change act ((shW a w).map (· + 1)) (x :: (a ++ L)) = x :: (a ++ act w L)
    rw [act_shift_cons, act_shW w a L]

lemma act_blockW3 : ∀ (a b c : List α), act (blockW a.length b.length) (a ++ (b ++ c)) = b ++ (a ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => by
    change act ((blockW a.length b.length).map (· + 1) ++ mvW b.length) (x :: (a ++ (b ++ c))) =
      b ++ (x :: (a ++ c))
    rw [act_append, act_shift_cons, act_blockW3 a b c, act_mvW]

variable {κ : Type*} (B : κ → List α)

/-- The flat word of the block swap at position `i`. -/
def swW : ℕ → List κ → List ℕ
  | 0, j :: k :: _ => blockW (B j).length (B k).length
  | i + 1, j :: J => shW (B j) (swW i J)
  | _, _ => []

lemma act_swW : ∀ (i : ℕ) (J : List κ), act (swW B i J) (J.flatMap B) = (swapAt i J).flatMap B
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, j :: k :: R => act_blockW3 (B j) (B k) (R.flatMap B)
  | _ + 1, [] => rfl
  | i + 1, j :: J => by
    change act (shW (B j) (swW B i J)) (B j ++ J.flatMap B) = B j ++ (swapAt i J).flatMap B
    rw [act_shW, act_swW i J]

/-- The flat word of a block-level word. -/
def flW : List ℕ → List κ → List ℕ
  | [], _ => []
  | i :: w, J => swW B i J ++ flW w (swapAt i J)

lemma act_flW : ∀ (w : List ℕ) (J : List κ), act (flW B w J) (J.flatMap B) = (act w J).flatMap B
  | [], _ => rfl
  | i :: w, J => by
    change act (swW B i J ++ flW B w (swapAt i J)) (J.flatMap B) = (act w (swapAt i J)).flatMap B
    rw [act_append, act_swW, act_flW w (swapAt i J)]

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} (X : ι → C)

/-- Words compose along concatenation, with the target identified by `act_append`. -/
lemma wordFam_append' : ∀ (u v : List ℕ) (l : List ι),
    wordFam X (u ++ v) l =
      wordFam X u l ≫ wordFam X v (act u l) ≫ eqToHom (congrArg (tensorFam X) (act_append u v l).symm)
  | [], v, l => by
    change wordFam X v l = 𝟙 _ ≫ wordFam X v l ≫ eqToHom _
    simp
  | i :: u, v, l => by
    change swapFam X i l ≫ wordFam X (u ++ v) (swapAt i l) =
      (swapFam X i l ≫ wordFam X u (swapAt i l)) ≫ wordFam X v (act u (swapAt i l)) ≫ eqToHom _
    rw [wordFam_append' u v (swapAt i l), Category.assoc]

/-! ### Words behind a prefix, and block swaps before a suffix -/

/-- **A word shifted past a prefix acts behind it.** -/
theorem wordFam_shW (w : List ℕ) : ∀ (a L : List ι),
    wordFam X (shW a w) (a ++ L) ≫ eqToHom (congrArg (tensorFam X) (act_shW w a L)) ≫
        (appIso X a (act w L)).hom =
      (appIso X a L).hom ≫ (tensorFam X a ◁ wordFam X w L)
  | [], L => by
    have e : eqToHom (congrArg (tensorFam X) (act_shW w [] L)) = 𝟙 _ := eqToHom_refl _ _
    rw [e]
    change wordFam X w L ≫ 𝟙 _ ≫ (λ_ _).inv = (λ_ _).inv ≫ _
    rw [Category.id_comp, leftUnitor_inv_naturality]
  | x :: a, L => by
    change wordFam X ((shW a w).map (· + 1)) (x :: (a ++ L)) ≫
        eqToHom (congrArg (tensorFam X) (act_shW w (x :: a) L)) ≫
          ((X x ◁ (appIso X a (act w L)).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X (act w L))).inv) =
      ((X x ◁ (appIso X a L).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X L)).inv) ≫
        ((X x ⊗ tensorFam X a) ◁ wordFam X w L)
    rw [wordFam_shift X x (shW a w) (a ++ L)]
    have key : eqToHom (congrArg (tensorFam X) (act_shift_cons (shW a w) x (a ++ L)).symm) ≫
        eqToHom (congrArg (tensorFam X) (act_shW w (x :: a) L)) =
        X x ◁ eqToHom (congrArg (tensorFam X) (act_shW w a L)) := by
      rw [eqToHom_trans, whiskerLeft_eqToHom']
    simp only [Category.assoc]
    rw [reassoc_of% key, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc (wordFam X (shW a w) (a ++ L)), wordFam_shW w a L, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, associator_inv_naturality_right]

/-- **The block symmetry of two blocks before a fixed suffix.** -/
theorem blockSwap3 : ∀ (a b c : List ι),
    wordFam X (blockW a.length b.length) (a ++ (b ++ c)) ≫
        eqToHom (congrArg (tensorFam X) (act_blockW3 a b c)) ≫
          (appIso X b (a ++ c)).hom ≫ (tensorFam X b ◁ (appIso X a c).hom) =
      (appIso X a (b ++ c)).hom ≫ (tensorFam X a ◁ (appIso X b c).hom) ≫
        (α_ (tensorFam X a) (tensorFam X b) (tensorFam X c)).inv ≫
          ((β_ (tensorFam X a) (tensorFam X b)).hom ▷ tensorFam X c) ≫
            (α_ (tensorFam X b) (tensorFam X a) (tensorFam X c)).hom
  | [], b, c => by
    have e : eqToHom (congrArg (tensorFam X) (act_blockW3 [] b c)) = 𝟙 _ := eqToHom_refl _ _
    have hb : (β_ (tensorFam X []) (tensorFam X b)).hom =
        (λ_ (tensorFam X b)).hom ≫ (ρ_ (tensorFam X b)).inv := by
      rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e, hb]
    change 𝟙 _ ≫ 𝟙 _ ≫ (appIso X b c).hom ≫ (tensorFam X b ◁ (λ_ (tensorFam X c)).inv) =
      (λ_ (tensorFam X (b ++ c))).inv ≫ (𝟙_ C ◁ (appIso X b c).hom) ≫ _
    rw [Category.id_comp, Category.id_comp, ← leftUnitor_inv_naturality_assoc]
    monoidal
  | x :: a, b, c => by
    change wordFam X ((blockW a.length b.length).map (· + 1) ++ mvW b.length) (x :: (a ++ (b ++ c))) ≫
        eqToHom (congrArg (tensorFam X) (act_blockW3 (x :: a) b c)) ≫ (appIso X b (x :: (a ++ c))).hom ≫
          (tensorFam X b ◁ ((X x ◁ (appIso X a c).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X c)).inv)) =
      ((X x ◁ (appIso X a (b ++ c)).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X (b ++ c))).inv) ≫
        ((X x ⊗ tensorFam X a) ◁ (appIso X b c).hom) ≫
          (α_ (X x ⊗ tensorFam X a) (tensorFam X b) (tensorFam X c)).inv ≫
            ((β_ (X x ⊗ tensorFam X a) (tensorFam X b)).hom ▷ tensorFam X c) ≫
              (α_ (tensorFam X b) (X x ⊗ tensorFam X a) (tensorFam X c)).hom
    obtain ⟨e1, he1⟩ := Out.eqToHom_of_eq
      (wordFam_append X ((blockW a.length b.length).map (· + 1)) (mvW b.length) (x :: (a ++ (b ++ c))))
    dsimp only at he1
    have h1 : wordFam X ((blockW a.length b.length).map (· + 1) ++ mvW b.length) (x :: (a ++ (b ++ c))) =
        (wordFam X ((blockW a.length b.length).map (· + 1)) (x :: (a ++ (b ++ c))) ≫
          wordFam X (mvW b.length) (act ((blockW a.length b.length).map (· + 1)) (x :: (a ++ (b ++ c))))) ≫
          eqToHom (congrArg (tensorFam X) e1).symm := by
      rw [← he1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hl : act ((blockW a.length b.length).map (· + 1)) (x :: (a ++ (b ++ c))) = x :: (b ++ (a ++ c)) := by
      rw [act_shift_cons, act_blockW3]
    rw [h1, wordFam_shift X x (blockW a.length b.length) (a ++ (b ++ c)), wordFam_congr X (mvW b.length) hl]
    have key : eqToHom (congrArg (tensorFam X)
        (act_shift_cons (blockW a.length b.length) x (a ++ (b ++ c))).symm) ≫
        eqToHom (congrArg (tensorFam X) hl) = X x ◁ eqToHom (congrArg (tensorFam X) (act_blockW3 a b c)) := by
      rw [eqToHom_trans, whiskerLeft_eqToHom']
    simp only [Category.assoc]
    rw [reassoc_of% key, eqToHom_trans_assoc, eqToHom_trans_assoc]
    erw [reassoc_of% (moveFront X x b (a ++ c))]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [← associator_naturality_right_assoc (tensorFam X b) (X x) (appIso X a c).hom,
      ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc (X x) (tensorFam X b) (appIso X a c).hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [blockSwap3 a b c, BraidedCategory.braiding_tensor_left_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal

/-! ### Flattening block tensors -/

variable {κ : Type*} (B : κ → List ι)

/-- The family of block tensors. -/
abbrev blkT : κ → C := fun j => tensorFam X (B j)

/-- **The flattening isomorphism** `T X (J.flatMap B) ≅ ⊗_{j ∈ J} T X (B j)`. -/
def flatIso : (J : List κ) → (tensorFam X (J.flatMap B) ≅ tensorFam (blkT X B) J)
  | [] => Iso.refl _
  | j :: J => appIso X (B j) (J.flatMap B) ≪≫ whiskerLeftIso (tensorFam X (B j)) (flatIso J)

omit [SymmetricCategory C] in
lemma appIso_eqToHom (a : List ι) {l l' : List ι} (h : l = l') :
    eqToHom (congrArg (fun m => tensorFam X (a ++ m)) h) ≫ (appIso X a l').hom =
      (appIso X a l).hom ≫ (tensorFam X a ◁ eqToHom (congrArg (tensorFam X) h)) := by
  subst h
  simp

omit [SymmetricCategory C] in
lemma flatIso_eqToHom {J J' : List κ} (h : J = J') :
    (flatIso X B J).hom ≫ eqToHom (congrArg (tensorFam (blkT X B)) h) =
      eqToHom (congrArg (fun l => tensorFam X (l.flatMap B)) h) ≫ (flatIso X B J').hom := by
  subst h
  simp

/-- **An adjacent block swap is a flat shuffle.** -/
theorem swapFam_flat : ∀ (i : ℕ) (J : List κ),
    wordFam X (swW B i J) (J.flatMap B) ≫ eqToHom (congrArg (tensorFam X) (act_swW B i J)) ≫
        (flatIso X B (swapAt i J)).hom =
      (flatIso X B J).hom ≫ swapFam (blkT X B) i J
  | 0, [] => by
    change 𝟙 _ ≫ eqToHom _ ≫ (flatIso X B []).hom = (flatIso X B []).hom ≫ 𝟙 _
    simp
  | 0, [j] => by
    change 𝟙 _ ≫ eqToHom _ ≫ (flatIso X B [j]).hom = (flatIso X B [j]).hom ≫ 𝟙 _
    simp
  | 0, j :: k :: R => by
    change wordFam X (blockW (B j).length (B k).length) (B j ++ (B k ++ R.flatMap B)) ≫
        eqToHom (congrArg (tensorFam X) (act_blockW3 (B j) (B k) (R.flatMap B))) ≫
          ((appIso X (B k) (B j ++ R.flatMap B)).hom ≫ (tensorFam X (B k) ◁
            ((appIso X (B j) (R.flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B R).hom)))) =
      ((appIso X (B j) (B k ++ R.flatMap B)).hom ≫ (tensorFam X (B j) ◁
          ((appIso X (B k) (R.flatMap B)).hom ≫ (tensorFam X (B k) ◁ (flatIso X B R).hom)))) ≫
        (α_ (tensorFam X (B j)) (tensorFam X (B k)) (tensorFam (blkT X B) R)).inv ≫
          ((β_ (tensorFam X (B j)) (tensorFam X (B k))).hom ▷ tensorFam (blkT X B) R) ≫
            (α_ (tensorFam X (B k)) (tensorFam X (B j)) (tensorFam (blkT X B) R)).hom
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (blockSwap3 X (B j) (B k) (R.flatMap B)),
      ← associator_naturality_right (tensorFam X (B k)) (tensorFam X (B j)) (flatIso X B R).hom,
      ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc (tensorFam X (B j)) (tensorFam X (B k)) (flatIso X B R).hom]
  | _ + 1, [] => by
    change 𝟙 _ ≫ eqToHom _ ≫ (flatIso X B []).hom = (flatIso X B []).hom ≫ 𝟙 _
    simp
  | i + 1, j :: J => by
    change wordFam X (shW (B j) (swW B i J)) (B j ++ J.flatMap B) ≫
        eqToHom _ ≫
          ((appIso X (B j) ((swapAt i J).flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B (swapAt i J)).hom)) =
      ((appIso X (B j) (J.flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B J).hom)) ≫
        (tensorFam X (B j) ◁ swapFam (blkT X B) i J)
    have e : (eqToHom (congrArg (tensorFam X) (act_swW B (i + 1) (j :: J))) :
        tensorFam X (act (shW (B j) (swW B i J)) (B j ++ J.flatMap B)) ⟶
          tensorFam X (B j ++ (swapAt i J).flatMap B)) =
        eqToHom (congrArg (tensorFam X) (act_shW (swW B i J) (B j) (J.flatMap B))) ≫
          eqToHom (congrArg (fun m => tensorFam X (B j ++ m)) (act_swW B i J)) :=
      (eqToHom_trans _ _).symm
    erw [e]
    rw [Category.assoc, reassoc_of% (appIso_eqToHom X (B j) (act_swW B i J)),
      reassoc_of% (wordFam_shW X (swW B i J) (B j) (J.flatMap B))]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [swapFam_flat i J]

/-- **Every block-level shuffle is a flat shuffle.** -/
theorem wordFam_flat : ∀ (w : List ℕ) (J : List κ),
    wordFam X (flW B w J) (J.flatMap B) ≫ eqToHom (congrArg (tensorFam X) (act_flW B w J)) ≫
        (flatIso X B (act w J)).hom =
      (flatIso X B J).hom ≫ wordFam (blkT X B) w J
  | [], J => by
    change 𝟙 _ ≫ eqToHom _ ≫ _ = _ ≫ 𝟙 _
    simp
  | i :: w, J => by
    change wordFam X (swW B i J ++ flW B w (swapAt i J)) (J.flatMap B) ≫ eqToHom _ ≫
        (flatIso X B (act w (swapAt i J))).hom =
      (flatIso X B J).hom ≫ swapFam (blkT X B) i J ≫ wordFam (blkT X B) w (swapAt i J)
    have e : (eqToHom (congrArg (tensorFam X) (act_flW B (i :: w) J)) :
        tensorFam X (act (swW B i J ++ flW B w (swapAt i J)) (J.flatMap B)) ⟶ _) =
        eqToHom (congrArg (tensorFam X) ((act_append (swW B i J) (flW B w (swapAt i J)) (J.flatMap B)).trans
          ((congrArg (act (flW B w (swapAt i J))) (act_swW B i J)).trans (act_flW B w (swapAt i J))))) := rfl
    erw [e]
    rw [wordFam_append', wordFam_congr X (flW B w (swapAt i J)) (act_swW B i J),
      ← reassoc_of% (swapFam_flat X B i J), ← wordFam_flat w (swapAt i J)]
    simp only [Category.assoc, eqToHom_trans_assoc]

section Perm

variable [DecidableEq ι] [DecidableEq κ]

/-- **The block-level permutation isomorphism is the flat one.** -/
theorem permMap_flat {J J' : List κ} (h : J.Perm J') (hB : (J.flatMap B).Perm (J'.flatMap B))
    (hnd : (J.flatMap B).Nodup) :
    (flatIso X B J).hom ≫ permMap (blkT X B) h = permMap X hB ≫ (flatIso X B J').hom := by
  have hw : act (flW B (permWord h) J) (J.flatMap B) = J'.flatMap B :=
    (act_flW B _ J).trans (congrArg (fun l => l.flatMap B) (act_permWord h))
  rw [permMap_eq X hnd hB _ hw, permMap, ← reassoc_of% (wordFam_flat X B (permWord h) J),
    flatIso_eqToHom X B (act_permWord h)]
  simp only [Category.assoc, eqToHom_trans_assoc]

end Perm

/-! ### Tensors of block maps -/

omit [SymmetricCategory C] in
lemma mapFam_comp {X Y Z : ι → C} (φ : ∀ k, X k ⟶ Y k) (ψ : ∀ k, Y k ⟶ Z k) :
    ∀ l : List ι, mapFam (fun k => φ k ≫ ψ k) l = mapFam φ l ≫ mapFam ψ l
  | [] => by simp [mapFam]
  | k :: l => by
    simp only [mapFam]
    rw [mapFam_comp φ ψ l, tensorHom_comp_tensorHom]

omit [SymmetricCategory C] in
lemma mapFam_id : ∀ l : List ι, mapFam (fun k => 𝟙 (X k)) l = 𝟙 _
  | [] => rfl
  | k :: l => by
    simp only [mapFam]
    rw [mapFam_id l, id_tensorHom_id]

variable {ι' : Type w'} {Y : ι' → C} (B' : κ → List ι') {ι'' : Type w''} {Z : ι'' → C} (B'' : κ → List ι'')

/-- **The tensor of block maps** `T X (J.flatMap B) ⟶ T Y (J.flatMap B')`. -/
def blockMap (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) (J : List κ) :
    tensorFam X (J.flatMap B) ⟶ tensorFam Y (J.flatMap B') :=
  (flatIso X B J).hom ≫ mapFam (X := blkT X B) (Y := blkT Y B') φ J ≫ (flatIso Y B' J).inv

omit [SymmetricCategory C] in
lemma blockMap_comp (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j))
    (ψ : ∀ j, tensorFam Y (B' j) ⟶ tensorFam Z (B'' j)) (J : List κ) :
    blockMap X B B'' (fun j => φ j ≫ ψ j) J = blockMap X B B' φ J ≫ blockMap Y B' B'' ψ J := by
  unfold blockMap
  rw [mapFam_comp (X := blkT X B) (Y := blkT Y B') (Z := blkT Z B'')]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [SymmetricCategory C] in
lemma blockMap_id (J : List κ) : blockMap X B B (fun j => 𝟙 (tensorFam X (B j))) J = 𝟙 _ := by
  unfold blockMap
  rw [mapFam_id (blkT X B), Category.id_comp, Iso.hom_inv_id]

/-- **Block maps commute with permutations of the blocks.** -/
theorem blockMap_perm [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ]
    (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) {J J' : List κ} (h : J.Perm J')
    (hB : (J.flatMap B).Perm (J'.flatMap B)) (hB' : (J.flatMap B').Perm (J'.flatMap B'))
    (hnd : (J.flatMap B).Nodup) (hnd' : (J.flatMap B').Nodup) :
    permMap X hB ≫ blockMap X B B' φ J' = blockMap X B B' φ J ≫ permMap Y hB' := by
  have e1 : permMap X hB = (flatIso X B J).hom ≫ permMap (blkT X B) h ≫ (flatIso X B J').inv := by
    rw [reassoc_of% (permMap_flat X B h hB hnd), Iso.hom_inv_id, Category.comp_id]
  have e2 : permMap Y hB' = (flatIso Y B' J).hom ≫ permMap (blkT Y B') h ≫ (flatIso Y B' J').inv := by
    rw [reassoc_of% (permMap_flat Y B' h hB' hnd'), Iso.hom_inv_id, Category.comp_id]
  rw [e1, e2]
  unfold blockMap
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (permMap_natural (X := blkT X B) (Y := blkT Y B') φ h)]

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

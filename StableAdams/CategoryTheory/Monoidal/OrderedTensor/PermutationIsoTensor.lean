module

public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockPermutation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Tensors of permutation isomorphisms

In a symmetric monoidal category, for a family `X : ι → C` and duplicate-free index lists:

* `permMap_eqToHom`, `permMap_symm_comp`: transports and inverses;
* `permMap_whiskerLeft`, `permMap_whiskerRight`: a permutation of one factor of a concatenation is,
  through `appIso`, the permutation of the concatenation;
* **`permMap_tensor`**: the tensor of two permutation isomorphisms is, through `appIso`, the permutation
  isomorphism of the appended permutation;
* `blockMap_cons`: the block tensor over `j :: J` is the tensor of the first block map with the rest;
* **`blockMap_permMap`**: a blockwise permutation is the flat permutation of the flattened lists.
-/

open CategoryTheory MonoidalCategory

universe v u w

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {ι : Type w} (X : ι → C)

section Perm

variable [DecidableEq ι]

/-- A permutation along an equality of lists is the transport. -/
lemma permMap_eqToHom {l l' : List ι} (h : l.Perm l') (e : l = l') (hnd : l.Nodup) :
    permMap X h = eqToHom (congrArg (tensorFam X) e) := by
  subst e
  rw [eqToHom_refl]
  exact permMap_refl X hnd

lemma permMap_symm_comp {l l' : List ι} (hnd : l.Nodup) (h : l.Perm l') :
    permMap X h.symm ≫ permMap X h = 𝟙 _ :=
  permMap_comp_symm X (h.nodup_iff.1 hnd) h.symm

/-- **A permutation of the second factor of a concatenation.** -/
theorem permMap_whiskerLeft (a : List ι) {b b' : List ι} (h₂ : b.Perm b') (h : (a ++ b).Perm (a ++ b'))
    (hnd : (a ++ b).Nodup) :
    (appIso X a b).hom ≫ (tensorFam X a ◁ permMap X h₂) = permMap X h ≫ (appIso X a b').hom := by
  have hw : act (shW a (permWord h₂)) (a ++ b) = a ++ b' :=
    (act_shW _ a b).trans (congrArg (a ++ ·) (act_permWord h₂))
  rw [permMap_eq X hnd h _ hw, permMap, MonoidalCategory.whiskerLeft_comp,
    ← reassoc_of% (wordFam_shW X (permWord h₂) a b), ← appIso_eqToHom X a (act_permWord h₂)]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- **A permutation of the first factor of a concatenation.** -/
theorem permMap_whiskerRight {a a' : List ι} (h₁ : a.Perm a') (b : List ι) (h : (a ++ b).Perm (a' ++ b))
    (hnd : (a ++ b).Nodup) :
    (appIso X a b).hom ≫ (permMap X h₁ ▷ tensorFam X b) = permMap X h ≫ (appIso X a' b).hom := by
  have hab : (a ++ b).Perm (b ++ a) := List.perm_append_comm
  have hba : (b ++ a).Perm (b ++ a') := h₁.append_left b
  have ha'b : (b ++ a').Perm (a' ++ b) := List.perm_append_comm
  have hnd₁ : (b ++ a).Nodup := hab.nodup_iff.1 hnd
  have hnd₂ : (b ++ a').Nodup := hba.nodup_iff.1 hnd₁
  have hnd₃ : (a' ++ b).Nodup := ha'b.nodup_iff.1 hnd₂
  have s₁ : (appIso X a b).hom ≫ (β_ (tensorFam X a) (tensorFam X b)).hom = permMap X hab ≫ (appIso X b a).hom := by
    rw [← blockSwap, permMap_eq X hnd hab _ (act_blockW a b), Category.assoc]
  have s₂ : (appIso X a' b).hom ≫ (β_ (tensorFam X a') (tensorFam X b)).hom =
      permMap X ha'b.symm ≫ (appIso X b a').hom := by
    rw [← blockSwap, permMap_eq X hnd₃ ha'b.symm _ (act_blockW a' b), Category.assoc]
  have s₃ : (appIso X b a').hom ≫ (β_ (tensorFam X a') (tensorFam X b)).inv = permMap X ha'b ≫ (appIso X a' b).hom := by
    rw [← Category.id_comp (appIso X b a').hom, ← permMap_comp_symm X hnd₂ ha'b]
    simp only [Category.assoc]
    rw [← reassoc_of% s₂, Iso.hom_inv_id, Category.comp_id]
  have nat : permMap X h₁ ▷ tensorFam X b =
      (β_ (tensorFam X a) (tensorFam X b)).hom ≫ (tensorFam X b ◁ permMap X h₁) ≫
        (β_ (tensorFam X a') (tensorFam X b)).inv := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [nat, reassoc_of% s₁, reassoc_of% (permMap_whiskerLeft X b h₁ hba hnd₁), s₃, ← Category.assoc,
    ← Category.assoc, permMap_trans X hnd hab hba, permMap_trans X hnd (hab.trans hba) ha'b]

/-- **The tensor of two permutation isomorphisms is the permutation of the concatenation.** -/
theorem permMap_tensor {a a' b b' : List ι} (h₁ : a.Perm a') (h₂ : b.Perm b') (h : (a ++ b).Perm (a' ++ b'))
    (hnd : (a ++ b).Nodup) :
    (appIso X a b).hom ≫ (permMap X h₁ ⊗ₘ permMap X h₂) = permMap X h ≫ (appIso X a' b').hom := by
  have hA : (a ++ b).Perm (a' ++ b) := h₁.append_right b
  have hB : (a' ++ b).Perm (a' ++ b') := h₂.append_left a'
  have hnd' : (a' ++ b).Nodup := hA.nodup_iff.1 hnd
  rw [MonoidalCategory.tensorHom_def, reassoc_of% (permMap_whiskerRight X h₁ b hA hnd),
    permMap_whiskerLeft X a' h₂ hB hnd', ← Category.assoc, permMap_trans X hnd hA hB]

end Perm

variable {κ : Type*}

omit [SymmetricCategory C] in
/-- **The block tensor over `j :: J`.** -/
lemma blockMap_cons {ι' : Type*} {Y : ι' → C} (B : κ → List ι) (B' : κ → List ι')
    (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) (j : κ) (J : List κ) :
    blockMap X B B' φ (j :: J) =
      (appIso X (B j) (J.flatMap B)).hom ≫ (φ j ⊗ₘ blockMap X B B' φ J) ≫ (appIso Y (B' j) (J.flatMap B')).inv := by
  unfold blockMap
  change ((appIso X (B j) (J.flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B J).hom)) ≫
      (φ j ⊗ₘ mapFam (X := blkT X B) (Y := blkT Y B') φ J) ≫
        ((tensorFam Y (B' j) ◁ (flatIso Y B' J).inv) ≫ (appIso Y (B' j) (J.flatMap B')).inv) = _
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

omit [SymmetricCategory C] in
lemma perm_flatMap_of {B B' : κ → List ι} (h : ∀ j, (B j).Perm (B' j)) :
    ∀ J : List κ, (J.flatMap B).Perm (J.flatMap B')
  | [] => List.Perm.refl _
  | j :: J => (h j).append (perm_flatMap_of h J)

variable [DecidableEq ι]

/-- **A blockwise permutation is the flat permutation.** -/
theorem blockMap_permMap {B B' : κ → List ι} (h : ∀ j, (B j).Perm (B' j)) :
    ∀ (J : List κ) (hJ : (J.flatMap B).Perm (J.flatMap B')), (J.flatMap B).Nodup →
      blockMap X B B' (fun j => permMap X (h j)) J = permMap X hJ
  | [], _, _ => by
    unfold blockMap
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp only [Category.id_comp]
    exact (permMap_refl X (l := []) List.nodup_nil).symm
  | j :: J, hJ, hnd => by
    have hnd₂ : (J.flatMap B).Nodup := List.Nodup.sublist (List.sublist_append_right (B j) _) hnd
    rw [blockMap_cons, blockMap_permMap h J (perm_flatMap_of h J) hnd₂,
      reassoc_of% (permMap_tensor X (h j) (perm_flatMap_of h J) hJ hnd), Iso.hom_inv_id, Category.comp_id]

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

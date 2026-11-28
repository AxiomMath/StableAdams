module

public import Mathlib.Data.List.Perm.Basic
public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockPermutation
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIsoTensor

@[expose] public section

/-!
# Labelled sum-diagram categories

For a symmetric monoidal category `C` and `n : ℕ`:

* `SObj C n`, **the labelled families over `⟨n⟩`**: a finite family `X : Fin k → C` with a labelling
  `π : Fin k → Fin (n + 1)` (label `0` is the base point); its fibre over `j` is the ordered list
  `fibL π j` of the indices labelled `j`;
* the category structure: a map is a family, over the non-base points `i`, of arrows between the
  ordered fibre tensors `T X (fibL π i.succ) ⟶ T X' (fibL π' i.succ)`;
* for a pointed map `f : Fin (n + 1) → Fin (m + 1)`, the **pushforward functor** `push f hf`, composing
  the labelling with `f` and acting on maps by the canonical permutation onto the flattened preimage
  blocks `blkL f i'`, the block tensor and the canonical permutation back;
* **`push_id`**: the pushforward along the identity is the identity functor.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

/-! ### Fibres and preimage blocks -/

section Lists

/-- The ordered fibre of a labelling over `j`. -/
def fibL {k n : ℕ} (π : Fin k → Fin (n + 1)) (j : Fin (n + 1)) : List (Fin k) :=
  (List.finRange k).filter fun s => decide (π s = j)

lemma mem_fibL {k n : ℕ} (π : Fin k → Fin (n + 1)) (j : Fin (n + 1)) (s : Fin k) :
    s ∈ fibL π j ↔ π s = j := by
  simp [fibL]

lemma nodup_fibL {k n : ℕ} (π : Fin k → Fin (n + 1)) (j : Fin (n + 1)) : (fibL π j).Nodup :=
  (List.nodup_finRange k).filter _

/-- The ordered non-base preimage of `i'.succ` under `f`. -/
def blkL {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (i' : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (f i.succ = i'.succ)

lemma mem_blkL {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (i' : Fin m) (i : Fin n) :
    i ∈ blkL f i' ↔ f i.succ = i'.succ := by
  simp [blkL]

lemma nodup_flat {k n : ℕ} (π : Fin k → Fin (n + 1)) (J : List (Fin n)) (hJ : J.Nodup) :
    (J.flatMap fun i => fibL π i.succ).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun _ _ => nodup_fibL π _, List.Pairwise.imp (fun {a b} hab => ?_) hJ⟩
  intro s hsa hsb
  rw [mem_fibL] at hsa hsb
  exact hab (Fin.succ_inj.1 (hsa.symm.trans hsb))

lemma nodup_blkL {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (i' : Fin m) : (blkL f i').Nodup :=
  (List.nodup_finRange n).filter _

/-- **The pushed-forward fibre is a permutation of the flattened preimage blocks.** -/
lemma perm_blk {k n m : ℕ} (π : Fin k → Fin (n + 1)) (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0)
    (i' : Fin m) :
    ((blkL f i').flatMap fun i => fibL π i.succ).Perm (fibL (fun s => f (π s)) i'.succ) := by
  refine List.perm_of_nodup_nodup_toFinset_eq (nodup_flat π _ (nodup_blkL f i')) (nodup_fibL _ _) ?_
  ext s
  simp only [List.mem_toFinset, List.mem_flatMap, mem_fibL, mem_blkL]
  constructor
  · rintro ⟨i, hi, hs⟩
    rw [hs]
    exact hi
  · intro h
    have h0 : π s ≠ 0 := fun h0 => by
      rw [h0, hf] at h
      exact Fin.succ_ne_zero _ h.symm
    obtain ⟨i, hi⟩ : ∃ i : Fin n, π s = i.succ := ⟨(π s).pred h0, (Fin.succ_pred _ h0).symm⟩
    exact ⟨i, by rw [← hi]; exact h, hi⟩

lemma blkL_id {n : ℕ} (i' : Fin n) : blkL (fun x : Fin (n + 1) => x) i' = [i'] := by
  refine List.perm_singleton.1 (List.perm_of_nodup_nodup_toFinset_eq (nodup_blkL _ i')
    (List.nodup_singleton i') ?_)
  ext i
  simp only [List.mem_toFinset, mem_blkL, List.mem_singleton]
  exact ⟨fun h => Fin.succ_inj.1 h, fun h => h ▸ rfl⟩

end Lists

/-! ### Block tensors over equal and singleton block lists -/

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {ι ι' κ : Type*} (X : ι → C) {Y : ι' → C} (B : κ → List ι) (B' : κ → List ι')

omit [SymmetricCategory C] in
lemma blockMap_nil (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) : blockMap X B B' φ [] = 𝟙 _ := by
  unfold blockMap
  exact (Category.id_comp _).trans (Category.id_comp _)

omit [SymmetricCategory C] in
lemma appIso_nil_right_hom {ι : Type*} (X : ι → C) (b : List ι) :
    (appIso X b []).hom = eqToHom (congrArg (tensorFam X) (List.append_nil b)) ≫ (ρ_ (tensorFam X b)).inv := by
  rw [← appIso_nil_right X b, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [SymmetricCategory C] in
lemma appIso_nil_right_inv {ι : Type*} (X : ι → C) (b : List ι) :
    (appIso X b []).inv = (ρ_ (tensorFam X b)).hom ≫ eqToHom (congrArg (tensorFam X) (List.append_nil b)).symm := by
  rw [← cancel_epi (appIso X b []).hom, Iso.hom_inv_id, appIso_nil_right_hom]
  simp

omit [SymmetricCategory C] in
/-- **The block tensor over a single block.** -/
lemma blockMap_singleton (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) (j : κ) :
    blockMap X B B' φ [j] = eqToHom (congrArg (tensorFam X) (List.append_nil (B j))) ≫ φ j ≫
      eqToHom (congrArg (tensorFam Y) (List.append_nil (B' j))).symm := by
  rw [blockMap_cons]
  change (appIso X (B j) []).hom ≫ (φ j ⊗ₘ blockMap X B B' φ []) ≫ (appIso Y (B' j) []).inv = _
  rw [blockMap_nil, appIso_nil_right_hom, appIso_nil_right_inv]
  erw [MonoidalCategory.tensorHom_id]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

end Blocks

/-! ### The categories -/

/-- **A labelled family over `⟨n⟩`.** -/
structure SObj (C : Type u) (n : ℕ) where
  /-- the number of entries -/
  k : ℕ
  /-- the labelling (`0` is the base point) -/
  π : Fin k → Fin (n + 1)
  /-- the entries -/
  X : Fin k → C

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {n m : ℕ}

instance instCategorySObj : Category.{v} (SObj C n) where
  Hom A B := ∀ i : Fin n, tensorFam A.X (fibL A.π i.succ) ⟶ tensorFam B.X (fibL B.π i.succ)
  id _ := fun _ => 𝟙 _
  comp φ ψ := fun i => φ i ≫ ψ i
  id_comp _ := funext fun _ => Category.id_comp _
  comp_id _ := funext fun _ => Category.comp_id _
  assoc _ _ _ := funext fun _ => Category.assoc _ _ _

@[ext]
lemma SObj.hom_ext {A B : SObj C n} {φ ψ : A ⟶ B} (h : ∀ i, φ i = ψ i) : φ = ψ := funext h

@[simp]
lemma SObj.comp_apply {A B D : SObj C n} (φ : A ⟶ B) (ψ : B ⟶ D) (i : Fin n) : (φ ≫ ψ) i = φ i ≫ ψ i := rfl

@[simp]
lemma SObj.id_apply (A : SObj C n) (i : Fin n) : (𝟙 A : A ⟶ A) i = 𝟙 _ := rfl

/-- The blocks of a labelled family. -/
abbrev blks (A : SObj C n) : Fin n → List (Fin A.k) := fun i => fibL A.π i.succ

/-- The pushforward of a labelled family along `f`. -/
def pushObj (f : Fin (n + 1) → Fin (m + 1)) (A : SObj C n) : SObj C m := ⟨A.k, fun s => f (A.π s), A.X⟩

variable [SymmetricCategory C]

/-- The pushforward of a map, on the fibre over `i'.succ`. -/
def pushMap (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) {A B : SObj C n} (φ : A ⟶ B) (i' : Fin m) :
    tensorFam A.X (fibL (fun s => f (A.π s)) i'.succ) ⟶ tensorFam B.X (fibL (fun s => f (B.π s)) i'.succ) :=
  permMap A.X (perm_blk A.π f hf i').symm ≫ blockMap A.X (blks A) (blks B) φ (blkL f i') ≫
    permMap B.X (perm_blk B.π f hf i')

/-- **The pushforward functor** along a pointed map. -/
def push (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) : SObj C n ⥤ SObj C m where
  obj := pushObj f
  map φ := pushMap f hf φ
  map_id A := by
    funext i'
    change permMap A.X (perm_blk A.π f hf i').symm ≫ blockMap A.X (blks A) (blks A) (fun i => 𝟙 _) (blkL f i') ≫
      permMap A.X (perm_blk A.π f hf i') = 𝟙 _
    rw [blockMap_id, Category.id_comp, permMap_symm_comp A.X (nodup_flat A.π _ (nodup_blkL f i'))]
  map_comp {A B D} φ ψ := by
    funext i'
    change permMap A.X (perm_blk A.π f hf i').symm ≫
        blockMap A.X (blks A) (blks D) (fun i => φ i ≫ ψ i) (blkL f i') ≫ permMap D.X (perm_blk D.π f hf i') =
      (permMap A.X (perm_blk A.π f hf i').symm ≫ blockMap A.X (blks A) (blks B) φ (blkL f i') ≫
        permMap B.X (perm_blk B.π f hf i')) ≫
      (permMap B.X (perm_blk B.π f hf i').symm ≫ blockMap B.X (blks B) (blks D) ψ (blkL f i') ≫
        permMap D.X (perm_blk D.π f hf i'))
    rw [blockMap_comp]
    simp only [Category.assoc]
    rw [reassoc_of% (permMap_comp_symm B.X (nodup_flat B.π _ (nodup_blkL f i')) (perm_blk B.π f hf i'))]

lemma push_obj (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) (A : SObj C n) :
    (push f hf).obj A = ⟨A.k, fun s => f (A.π s), A.X⟩ := rfl

lemma push_map_apply (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) {A B : SObj C n} (φ : A ⟶ B) (i' : Fin m) :
    (push f hf).map φ i' = permMap A.X (perm_blk A.π f hf i').symm ≫
      blockMap A.X (blks A) (blks B) φ (blkL f i') ≫ permMap B.X (perm_blk B.π f hf i') := rfl

lemma push_id_aux {A B : SObj C n} (φ : A ⟶ B) (i' : Fin n) (L : List (Fin n)) (hL : L = [i'])
    (h₁ : (L.flatMap (blks A)).Perm (fibL A.π i'.succ)) (h₂ : (L.flatMap (blks B)).Perm (fibL B.π i'.succ)) :
    permMap A.X h₁.symm ≫ blockMap A.X (blks A) (blks B) φ L ≫ permMap B.X h₂ = φ i' := by
  subst hL
  rw [blockMap_singleton, permMap_eqToHom A.X h₁.symm (List.append_nil _).symm (nodup_fibL _ _),
    permMap_eqToHom B.X h₂ (List.append_nil _) (h₂.nodup_iff.2 (nodup_fibL _ _))]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans]
  simp

/-- **The pushforward along the identity is the identity functor.** -/
theorem push_id : push (C := C) (fun x : Fin (n + 1) => x) rfl = 𝟭 (SObj C n) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun A B φ => ?_
  change (push (C := C) (fun x : Fin (n + 1) => x) rfl).map φ = 𝟙 _ ≫ φ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply SObj.hom_ext
  intro i'
  rw [push_map_apply]
  exact push_id_aux φ i' _ (blkL_id i') (perm_blk A.π _ rfl i') (perm_blk B.π _ rfl i')

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

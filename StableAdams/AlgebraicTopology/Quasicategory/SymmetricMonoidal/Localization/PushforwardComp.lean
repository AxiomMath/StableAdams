module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamily
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockAssociativity
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.PermutationIsoTensor

@[expose] public section

/-!
# Strict composition of pushforwards

For pointed maps `f : Fin (n + 1) → Fin (m + 1)` and `g : Fin (m + 1) → Fin (p + 1)`:

* `blockMap_reorder`: a block tensor over a reordered block list, through the permutation isomorphisms;
* `perm_blkL_comp`: the preimage blocks of `g ∘ f` are a permutation of the flattened preimage blocks of
  `f` over the preimage blocks of `g`;
* **`push_comp`**: the pushforward along `g ∘ f` is literally the composite of the pushforwards,
  `push (g ∘ f) = push f ⋙ push g`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

section Reorder

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {ι ι' κ : Type*} [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] (X : ι → C) {Y : ι' → C}
  (B : κ → List ι) (B' : κ → List ι')

/-- **A block tensor over a reordered block list.** -/
lemma blockMap_reorder (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) {J J' : List κ} (h : J.Perm J')
    (hB : (J.flatMap B).Perm (J'.flatMap B)) (hB' : (J.flatMap B').Perm (J'.flatMap B'))
    (hnd : (J.flatMap B).Nodup) (hnd' : (J.flatMap B').Nodup) :
    blockMap X B B' φ J = permMap X hB ≫ blockMap X B B' φ J' ≫ permMap Y hB'.symm := by
  rw [reassoc_of% (blockMap_perm X B B' φ h hB hB' hnd hnd'), permMap_comp_symm Y hnd' hB', Category.comp_id]

end Reorder

/-- The preimage blocks of `g ∘ f`, as a permutation of the flattened preimage blocks. -/
lemma perm_blkL_comp {n m p : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (p + 1))
    (hg : g 0 = 0) (i'' : Fin p) :
    ((blkL g i'').flatMap (blkL f)).Perm (blkL (fun x => g (f x)) i'') :=
  perm_blk (fun i => f i.succ) g hg i''

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {n m p : ℕ}

lemma push_comp_aux (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) (g : Fin (m + 1) → Fin (p + 1))
    (hg : g 0 = 0) (hgf : g (f 0) = 0) {A B : SObj C n} (φ : A ⟶ B) (i'' : Fin p) :
    (push (fun x => g (f x)) hgf).map φ i'' = (push g hg).map ((push f hf).map φ) i'' := by
  -- the reordering of the blocks
  have hK := perm_blkL_comp f g hg i''
  have hBA : (((blkL g i'').flatMap (blkL f)).flatMap (blks A)).Perm ((blkL (fun x => g (f x)) i'').flatMap (blks A)) :=
    hK.flatMap_right _
  have hBB : (((blkL g i'').flatMap (blkL f)).flatMap (blks B)).Perm ((blkL (fun x => g (f x)) i'').flatMap (blks B)) :=
    hK.flatMap_right _
  have ndA : (((blkL g i'').flatMap (blkL f)).flatMap (blks A)).Nodup :=
    hBA.nodup_iff.2 (nodup_flat A.π _ (nodup_blkL _ i''))
  have ndB : (((blkL g i'').flatMap (blkL f)).flatMap (blks B)).Nodup :=
    hBB.nodup_iff.2 (nodup_flat B.π _ (nodup_blkL _ i''))
  -- the blockwise permutations
  have h₁ := perm_flatMap_of (fun i' => (perm_blk A.π f hf i').symm) (blkL g i'')
  have h₃ := perm_flatMap_of (fun i' => perm_blk B.π f hf i') (blkL g i'')
  have nd₁ : ((blkL g i'').flatMap fun i' => fibL (fun s => f (A.π s)) i'.succ).Nodup :=
    nodup_flat _ _ (nodup_blkL g i'')
  have nd₃ : ((blkL g i'').flatMap fun i' => (blkL f i').flatMap (blks B)).Nodup :=
    h₃.nodup_iff.2 (nodup_flat _ _ (nodup_blkL g i''))
  have e₁ : (blkL g i'').flatMap (fun i' => (blkL f i').flatMap (blks A)) =
      ((blkL g i'').flatMap (blkL f)).flatMap (blks A) := (flatMap_flatMap' (blks A) (blkL f) (blkL g i'')).symm
  have e₃ : ((blkL g i'').flatMap (blkL f)).flatMap (blks B) =
      (blkL g i'').flatMap (fun i' => (blkL f i').flatMap (blks B)) := flatMap_flatMap' (blks B) (blkL f) (blkL g i'')
  have key : blockMap A.X (fun i' => fibL (fun s => f (A.π s)) i'.succ) (fun i' => fibL (fun s => f (B.π s)) i'.succ)
        ((push f hf).map φ) (blkL g i'') =
      permMap A.X h₁ ≫ permMap A.X (List.Perm.of_eq e₁) ≫ permMap A.X hBA ≫
        blockMap A.X (blks A) (blks B) φ (blkL (fun x => g (f x)) i'') ≫ permMap B.X hBB.symm ≫
          permMap B.X (List.Perm.of_eq e₃) ≫ permMap B.X h₃ := by
    change blockMap A.X _ _ (fun i' => permMap A.X (perm_blk A.π f hf i').symm ≫
      (blockMap A.X (blks A) (blks B) φ (blkL f i') ≫ permMap B.X (perm_blk B.π f hf i'))) (blkL g i'') = _
    rw [blockMap_comp, blockMap_comp, blockMap_permMap A.X _ (blkL g i'') h₁ nd₁,
      blockMap_permMap B.X _ (blkL g i'') h₃ nd₃, blockMap_flatMap,
      blockMap_reorder A.X (blks A) (blks B) φ hK hBA hBB ndA ndB,
      permMap_eqToHom A.X (List.Perm.of_eq e₁) e₁ (h₁.nodup_iff.1 nd₁),
      permMap_eqToHom B.X (List.Perm.of_eq e₃) e₃ ndB]
    simp only [Category.assoc]
  rw [push_map_apply, push_map_apply]
  change permMap A.X _ ≫ blockMap A.X (blks A) (blks B) φ (blkL (fun x => g (f x)) i'') ≫ permMap B.X _ =
    permMap A.X (perm_blk (fun s => f (A.π s)) g hg i'').symm ≫
      blockMap A.X (fun i' => fibL (fun s => f (A.π s)) i'.succ) (fun i' => fibL (fun s => f (B.π s)) i'.succ)
        ((push f hf).map φ) (blkL g i'') ≫
        permMap B.X (perm_blk (fun s => f (B.π s)) g hg i'')
  rw [key]
  simp only [Category.assoc]
  rw [reassoc_of% (permMap_trans A.X (nodup_fibL _ _) _ h₁), reassoc_of% (permMap_trans A.X (nodup_fibL _ _) _ _),
    reassoc_of% (permMap_trans A.X (nodup_fibL _ _) _ _), reassoc_of% (permMap_trans B.X (nodup_flat B.π _ (nodup_blkL _ i'')) _ _),
    reassoc_of% (permMap_trans B.X (nodup_flat B.π _ (nodup_blkL _ i'')) _ _),
    permMap_trans B.X (nodup_flat B.π _ (nodup_blkL _ i'')) _ _]

/-- **Pushforwards compose strictly.** -/
theorem push_comp (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) (g : Fin (m + 1) → Fin (p + 1))
    (hg : g 0 = 0) (hgf : g (f 0) = 0) :
    push (C := C) (fun x => g (f x)) hgf = push f hf ⋙ push g hg := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun A B φ => ?_
  change (push (C := C) (fun x => g (f x)) hgf).map φ = 𝟙 _ ≫ (push g hg).map ((push f hf).map φ) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply SObj.hom_ext
  intro i''
  exact push_comp_aux f hf g hg hgf φ i''

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

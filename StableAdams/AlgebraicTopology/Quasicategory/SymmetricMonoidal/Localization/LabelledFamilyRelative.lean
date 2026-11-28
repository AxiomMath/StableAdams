module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamily
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The relative structure of the labelled sum-diagram categories

For a multiplicative class `W` of maps of a symmetric monoidal category `C`, containing the
isomorphisms and closed under tensor products of maps:

* `WSD W`, the weak maps of `SObj C n`: those whose components over every non-base point are in `W`;
  it is multiplicative;
* `W_mapFam`, `W_blockMap`, `W_permMap`: tensors of weak maps, block tensors of weak maps and
  permutation isomorphisms are weak;
* **`push_rel`**: every pushforward functor is a relative functor
  `(SObj C n, WSD W) ⟶ (SObj C m, WSD W)`.
-/

open CategoryTheory MonoidalCategory MorphismProperty

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {n m : ℕ} (W : MorphismProperty C)

/-- **The weak maps of labelled families**: componentwise weak. -/
def WSD : MorphismProperty (SObj C n) := fun _ _ φ => ∀ i, W (φ i)

lemma WSD_iff {A B : SObj C n} (φ : A ⟶ B) : WSD W φ ↔ ∀ i, W (φ i) := Iff.rfl

instance [MorphismProperty.IsMultiplicative W] : MorphismProperty.IsMultiplicative (WSD (n := n) W) where
  id_mem _ _ := MorphismProperty.id_mem W _
  comp_mem _ _ hφ hψ i := MorphismProperty.comp_mem W _ _ (hφ i) (hψ i)

variable [MorphismProperty.IsMultiplicative W] (hiso : MorphismProperty.isomorphisms C ≤ W)
  (htensor : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), W f → W g → W (f ⊗ₘ g))

include htensor in
/-- Tensors of weak maps are weak. -/
lemma W_mapFam {ι : Type*} {X Y : ι → C} (φ : ∀ k, X k ⟶ Y k) (hφ : ∀ k, W (φ k)) :
    ∀ l : List ι, W (mapFam φ l)
  | [] => MorphismProperty.id_mem W _
  | k :: l => htensor _ _ (hφ k) (W_mapFam φ hφ l)

include hiso htensor in
/-- Block tensors of weak maps are weak. -/
lemma W_blockMap {ι ι' κ : Type*} (X : ι → C) {Y : ι' → C} (B : κ → List ι) (B' : κ → List ι')
    (φ : ∀ j, tensorFam X (B j) ⟶ tensorFam Y (B' j)) (hφ : ∀ j, W (φ j)) (J : List κ) :
    W (blockMap X B B' φ J) := by
  unfold blockMap
  refine MorphismProperty.comp_mem W _ _ (hiso _ (Iso.isIso_hom _)) (MorphismProperty.comp_mem W _ _ ?_ (hiso _ (Iso.isIso_inv _)))
  exact W_mapFam W htensor (X := blkT X B) (Y := blkT Y B') φ hφ J

variable [SymmetricCategory C]

omit [MorphismProperty.IsMultiplicative W] in
include hiso in
/-- Permutation isomorphisms are weak. -/
lemma W_permMap {ι : Type*} [DecidableEq ι] (X : ι → C) {l l' : List ι} (h : l.Perm l') (hnd : l.Nodup) :
    W (permMap X h) :=
  hiso _ (Iso.isIso_hom (permIso X hnd h))

include hiso htensor in
/-- **Pushforwards are relative functors.** -/
theorem push_rel (f : Fin (n + 1) → Fin (m + 1)) (hf : f 0 = 0) :
    WSD (n := n) W ≤ (WSD (n := m) W).inverseImage (push f hf) := fun A B φ hφ i' => by
  rw [push_map_apply]
  exact MorphismProperty.comp_mem W _ _ (W_permMap W hiso A.X _ (nodup_fibL _ _))
    (MorphismProperty.comp_mem W _ _ (W_blockMap W hiso htensor A.X (blks A) (blks B) φ hφ (blkL f i'))
      (W_permMap W hiso B.X _ (nodup_flat B.π _ (nodup_blkL f i'))))

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

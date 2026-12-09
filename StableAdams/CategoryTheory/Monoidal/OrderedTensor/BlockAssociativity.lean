module

public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockPermutation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Associativity of block tensors

In a monoidal category, for a family `X : ι → C`:

* **`appIso_assoc`**: the concatenation isomorphisms are associative up to the associator;
* **`flatIso_append`**: flattening a concatenation of block lists is the concatenation of the
  flattenings;
* `flatIso_natural`: flattening is natural in component arrows; `mapFamIso`, the tensor of a family of
  isomorphisms;
* **`flatIso_flatMap`**: flattening blocks of blocks `K : μ → List κ`, `B : κ → List ι` in one step or
  in two steps agrees;
* **`blockMap_flatMap`**: the tensor of block maps over blocks of blocks is the tensor of block maps
  over the flattened blocks.
-/

open CategoryTheory MonoidalCategory

universe v u w w'

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification.Shuffle

section Lists

variable {α κ μ : Type*} (B : κ → List α)

lemma flatMap_append' : ∀ (J₁ J₂ : List κ), (J₁ ++ J₂).flatMap B = J₁.flatMap B ++ J₂.flatMap B
  | [], _ => rfl
  | j :: J₁, J₂ => by
    change B j ++ (J₁ ++ J₂).flatMap B = (B j ++ J₁.flatMap B) ++ J₂.flatMap B
    rw [flatMap_append' J₁ J₂, List.append_assoc]

variable (K : μ → List κ)

lemma flatMap_flatMap' : ∀ J : List μ, (J.flatMap K).flatMap B = J.flatMap fun m => (K m).flatMap B
  | [] => rfl
  | m :: J => by
    change (K m ++ J.flatMap K).flatMap B = (K m).flatMap B ++ J.flatMap fun m => (K m).flatMap B
    rw [flatMap_append', flatMap_flatMap' J]

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {ι : Type w} (X : ι → C)

/-- **The concatenation isomorphisms are associative.** -/
theorem appIso_assoc : ∀ (a b c : List ι),
    eqToHom (congrArg (tensorFam X) (List.append_assoc a b c).symm) ≫ (appIso X (a ++ b) c).hom ≫
        ((appIso X a b).hom ▷ tensorFam X c) =
      (appIso X a (b ++ c)).hom ≫ (tensorFam X a ◁ (appIso X b c).hom) ≫
        (α_ (tensorFam X a) (tensorFam X b) (tensorFam X c)).inv
  | [], b, c => by
    have e : eqToHom (congrArg (tensorFam X) (List.append_assoc [] b c).symm) = 𝟙 _ := eqToHom_refl _ _
    rw [e, Category.id_comp]
    change (appIso X b c).hom ≫ ((λ_ (tensorFam X b)).inv ▷ tensorFam X c) =
      (λ_ (tensorFam X (b ++ c))).inv ≫ (𝟙_ C ◁ (appIso X b c).hom) ≫ _
    rw [← leftUnitor_inv_naturality_assoc]
    monoidal
  | x :: a, b, c => by
    change eqToHom (congrArg (tensorFam X) (List.append_assoc (x :: a) b c).symm) ≫
        ((X x ◁ (appIso X (a ++ b) c).hom) ≫ (α_ (X x) (tensorFam X (a ++ b)) (tensorFam X c)).inv) ≫
          (((X x ◁ (appIso X a b).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X b)).inv) ▷ tensorFam X c) =
      ((X x ◁ (appIso X a (b ++ c)).hom) ≫ (α_ (X x) (tensorFam X a) (tensorFam X (b ++ c))).inv) ≫
        ((X x ⊗ tensorFam X a) ◁ (appIso X b c).hom) ≫
          (α_ (X x ⊗ tensorFam X a) (tensorFam X b) (tensorFam X c)).inv
    have e : eqToHom (congrArg (tensorFam X) (List.append_assoc (x :: a) b c).symm) =
        X x ◁ eqToHom (congrArg (tensorFam X) (List.append_assoc a b c).symm) := by
      rw [whiskerLeft_eqToHom']
    rw [e]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    rw [← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [appIso_assoc a b c]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal

variable {κ : Type*} (B : κ → List ι)

/-- **Flattening a concatenation of block lists.** -/
theorem flatIso_append : ∀ (J₁ J₂ : List κ),
    eqToHom (congrArg (tensorFam X) (flatMap_append' B J₁ J₂)) ≫
        (appIso X (J₁.flatMap B) (J₂.flatMap B)).hom ≫ ((flatIso X B J₁).hom ⊗ₘ (flatIso X B J₂).hom) =
      (flatIso X B (J₁ ++ J₂)).hom ≫ (appIso (blkT X B) J₁ J₂).hom
  | [], J₂ => by
    have e : eqToHom (congrArg (tensorFam X) (flatMap_append' B [] J₂)) = 𝟙 _ := eqToHom_refl _ _
    rw [e]
    change 𝟙 _ ≫ (λ_ _).inv ≫ (𝟙 _ ⊗ₘ (flatIso X B J₂).hom) = (flatIso X B J₂).hom ≫ (λ_ _).inv
    rw [Category.id_comp, MonoidalCategory.id_tensorHom, ← leftUnitor_inv_naturality]
  | j :: J₁, J₂ => by
    change eqToHom (congrArg (tensorFam X) (flatMap_append' B (j :: J₁) J₂)) ≫
        (appIso X (B j ++ J₁.flatMap B) (J₂.flatMap B)).hom ≫
          (((appIso X (B j) (J₁.flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B J₁).hom)) ⊗ₘ
            (flatIso X B J₂).hom) =
      ((appIso X (B j) ((J₁ ++ J₂).flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B (J₁ ++ J₂)).hom)) ≫
        ((tensorFam X (B j) ◁ (appIso (blkT X B) J₁ J₂).hom) ≫
          (α_ (tensorFam X (B j)) (tensorFam (blkT X B) J₁) (tensorFam (blkT X B) J₂)).inv)
    have e : eqToHom (congrArg (tensorFam X) (flatMap_append' B (j :: J₁) J₂)) =
        eqToHom (congrArg (fun m => tensorFam X (B j ++ m)) (flatMap_append' B J₁ J₂)) ≫
          eqToHom (congrArg (tensorFam X) (List.append_assoc (B j) (J₁.flatMap B) (J₂.flatMap B)).symm) :=
      (eqToHom_trans _ _).symm
    erw [e]
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% (appIso_assoc X (B j) (J₁.flatMap B) (J₂.flatMap B)),
      reassoc_of% (appIso_eqToHom X (B j) (flatMap_append' B J₁ J₂)),
      ← MonoidalCategory.whiskerLeft_comp_assoc (tensorFam X (B j)) (flatIso X B (J₁ ++ J₂)).hom,
      ← flatIso_append J₁ J₂]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal

/-- **Flattening is natural in component arrows.** -/
theorem flatIso_natural {Y : ι → C} (φ : ∀ k, X k ⟶ Y k) : ∀ J : List κ,
    mapFam φ (J.flatMap B) ≫ (flatIso Y B J).hom =
      (flatIso X B J).hom ≫ mapFam (X := blkT X B) (Y := blkT Y B) (fun j => mapFam φ (B j)) J
  | [] => by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  | j :: J => by
    change mapFam φ (B j ++ J.flatMap B) ≫
        ((appIso Y (B j) (J.flatMap B)).hom ≫ (tensorFam Y (B j) ◁ (flatIso Y B J).hom)) =
      ((appIso X (B j) (J.flatMap B)).hom ≫ (tensorFam X (B j) ◁ (flatIso X B J).hom)) ≫
        (mapFam φ (B j) ⊗ₘ mapFam (X := blkT X B) (Y := blkT Y B) (fun j => mapFam φ (B j)) J)
    rw [← Category.assoc, appIso_natural φ (B j) (J.flatMap B), Category.assoc, Category.assoc,
      ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, flatIso_natural φ J, Category.comp_id, Category.id_comp]

variable {X} in
/-- **The tensor of a family of isomorphisms.** -/
def mapFamIso {Y : ι → C} (e : ∀ k, X k ≅ Y k) (l : List ι) : tensorFam X l ≅ tensorFam Y l where
  hom := mapFam (fun k => (e k).hom) l
  inv := mapFam (fun k => (e k).inv) l
  hom_inv_id := by
    rw [← mapFam_comp]
    simp only [Iso.hom_inv_id]
    exact mapFam_id X l
  inv_hom_id := by
    rw [← mapFam_comp]
    simp only [Iso.inv_hom_id]
    exact mapFam_id Y l

variable {μ : Type*} (K : μ → List κ)

/-- **Flattening blocks of blocks in one step or in two.** -/
theorem flatIso_flatMap : ∀ J : List μ,
    eqToHom (congrArg (tensorFam X) (flatMap_flatMap' B K J).symm) ≫ (flatIso X B (J.flatMap K)).hom ≫
        (flatIso (blkT X B) K J).hom =
      (flatIso X (fun m => (K m).flatMap B) J).hom ≫
        mapFam (X := blkT X fun m => (K m).flatMap B) (Y := blkT (blkT X B) K)
          (fun m => (flatIso X B (K m)).hom) J
  | [] => by
    change eqToHom _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  | m :: J => by
    change eqToHom (congrArg (tensorFam X) (flatMap_flatMap' B K (m :: J)).symm) ≫
        (flatIso X B (K m ++ J.flatMap K)).hom ≫
          ((appIso (blkT X B) (K m) (J.flatMap K)).hom ≫
            (tensorFam (blkT X B) (K m) ◁ (flatIso (blkT X B) K J).hom)) =
      ((appIso X ((K m).flatMap B) (J.flatMap fun m => (K m).flatMap B)).hom ≫
          (tensorFam X ((K m).flatMap B) ◁ (flatIso X (fun m => (K m).flatMap B) J).hom)) ≫
        ((flatIso X B (K m)).hom ⊗ₘ mapFam (X := blkT X fun m => (K m).flatMap B) (Y := blkT (blkT X B) K)
          (fun m => (flatIso X B (K m)).hom) J)
    simp only [Category.assoc]
    rw [← reassoc_of% (flatIso_append X B (K m) (J.flatMap K))]
    have e2 : eqToHom (congrArg (tensorFam X) (flatMap_flatMap' B K (m :: J)).symm) ≫
        eqToHom (congrArg (tensorFam X) (flatMap_append' B (K m) (J.flatMap K))) =
        eqToHom (congrArg (fun l => tensorFam X ((K m).flatMap B ++ l)) (flatMap_flatMap' B K J).symm) :=
      eqToHom_trans _ _
    rw [reassoc_of% e2, reassoc_of% (appIso_eqToHom X ((K m).flatMap B) (flatMap_flatMap' B K J).symm)]
    simp only [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [flatIso_flatMap J]

/-- The two-step flattening, as an equality of isomorphisms. -/
lemma flatIso_flatMap_iso (J : List μ) :
    flatIso X (fun m => (K m).flatMap B) J ≪≫
        mapFamIso (X := blkT X fun m => (K m).flatMap B) (Y := blkT (blkT X B) K)
          (fun m => flatIso X B (K m)) J =
      eqToIso (congrArg (tensorFam X) (flatMap_flatMap' B K J).symm) ≪≫ flatIso X B (J.flatMap K) ≪≫
        flatIso (blkT X B) K J :=
  Iso.ext (flatIso_flatMap X B K J).symm

variable {ι' : Type w'} {Y : ι' → C} (B' : κ → List ι')

/-- **Block maps over blocks of blocks are block maps over the flattened blocks.** -/
theorem blockMap_flatMap (φ : ∀ i, tensorFam X (B i) ⟶ tensorFam Y (B' i)) (J : List μ) :
    blockMap X (fun m => (K m).flatMap B) (fun m => (K m).flatMap B') (fun m => blockMap X B B' φ (K m)) J =
      eqToHom (congrArg (tensorFam X) (flatMap_flatMap' B K J).symm) ≫ blockMap X B B' φ (J.flatMap K) ≫
        eqToHom (congrArg (tensorFam Y) (flatMap_flatMap' B' K J)) := by
  have hY := congrArg Iso.inv (flatIso_flatMap_iso Y B' K J)
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc] at hY
  unfold blockMap
  rw [mapFam_comp (X := blkT X fun m => (K m).flatMap B) (Y := blkT (blkT X B) K)
      (Z := blkT Y fun m => (K m).flatMap B'),
    mapFam_comp (X := blkT (blkT X B) K) (Y := blkT (blkT Y B') K) (Z := blkT Y fun m => (K m).flatMap B'),
    Category.assoc, Category.assoc, ← reassoc_of% (flatIso_flatMap X B K J)]
  change _ ≫ _ ≫ _ ≫ _ ≫ (mapFamIso (X := blkT Y fun m => (K m).flatMap B') (Y := blkT (blkT Y B') K)
      (fun m => flatIso Y B' (K m)) J).inv ≫ (flatIso Y (fun m => (K m).flatMap B') J).inv = _
  rw [hY, ← reassoc_of% (flatIso_natural (blkT X B) K (Y := blkT Y B') φ J), Iso.hom_inv_id_assoc]
  simp only [Category.assoc]

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

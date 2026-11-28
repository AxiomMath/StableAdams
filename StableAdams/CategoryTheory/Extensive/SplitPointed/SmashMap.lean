module

public import StableAdams.CategoryTheory.Extensive.SplitPointed.Smash
import Aesop.Main
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the split pointed smash
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section functor

variable {B X₁ Y₁ X₂ Y₂ : C} {p₁ : X₁ ⟶ B} {q₁ : Y₁ ⟶ B} {p₂ : X₂ ⟶ B} {q₂ : Y₂ ⟶ B}

/-- A pointed `B`-map of split objects. -/
@[ext]
structure SplitHom (p₁ : X₁ ⟶ B) (p₂ : X₂ ⟶ B) where
  /-- The underlying map. -/
  hom : B ⨿ X₁ ⟶ B ⨿ X₂
  base : coprod.inl ≫ hom = coprod.inl := by cat_disch
  comm : hom ≫ splitStr p₂ = splitStr p₁ := by cat_disch

attribute [reassoc (attr := simp)] SplitHom.base SplitHom.comm

variable (f : SplitHom p₁ p₂) (g : SplitHom q₁ q₂)

/-- The product of two pointed maps. -/
noncomputable def splitProdMap : splitProd p₁ q₁ ⟶ splitProd p₂ q₂ :=
  pullback.map _ _ _ _ f.hom g.hom (𝟙 B) (by rw [Category.comp_id, f.comm])
    (by rw [Category.comp_id, g.comm])

@[reassoc (attr := simp)] lemma splitProdMap_fst :
    splitProdMap f g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.hom := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma splitProdMap_snd :
    splitProdMap f g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g.hom := pullback.lift_snd _ _ _

/-- The induced map of smashes. -/
noncomputable def smashMap : splitSmash p₁ q₁ ⟶ splitSmash p₂ q₂ :=
  coprod.desc coprod.inl (smashSec p₁ q₁ ≫ splitProdMap f g ≫ smashQ p₂ q₂)

lemma pbL₁_splitProdMap : pbL₁ (splitStr p₁) (splitStr q₁) ≫ splitProdMap f g =
    pullback.map _ _ _ _ (𝟙 B) g.hom (𝟙 B) (by simp) (by simp) ≫
      pbL₁ (splitStr p₂) (splitStr q₂) := by
  apply pullback.hom_ext <;> simp

lemma pbR₁_splitProdMap : pbR₁ (splitStr q₁) (splitStr p₁) ≫ splitProdMap f g =
    pullback.map _ _ _ _ f.hom (𝟙 B) (𝟙 B) (by simp) (by simp) ≫
      pbR₁ (splitStr q₂) (splitStr p₂) := by
  apply pullback.hom_ext <;> simp

/-- Naturality of the smash quotient. -/
lemma smashQ_smashMap : smashQ p₁ q₁ ≫ smashMap f g = splitProdMap f g ≫ smashQ p₂ q₂ := by
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := (smashQ_factor_iff p₁ q₁ coprod.inl
    (splitProdMap f g ≫ smashQ p₂ q₂)).mpr ⟨by
      rw [← Category.assoc, pbL₁_splitProdMap, Category.assoc, pbL₁_smashQ]
      simp only [prodToBase, ← Category.assoc]
      congr 1
      simp, by
      rw [← Category.assoc, pbR₁_splitProdMap, Category.assoc, pbR₁_smashQ]
      simp only [prodToBase, ← Category.assoc]
      congr 1
      simp⟩
  have : k = smashMap f g := by
    apply coprod.hom_ext
    · rw [hk1, smashMap, coprod.inl_desc]
    · rw [smashMap, coprod.inr_desc, ← hk2, ← Category.assoc, smashSec_smashQ]
  rw [← this, hk2]

lemma smashMap_inl : coprod.inl ≫ smashMap f g = coprod.inl := coprod.inl_desc _ _

/-- The identity pointed map. -/
noncomputable def SplitHom.id (p : X₁ ⟶ B) : SplitHom p p where
  hom := 𝟙 _

/-- Composition of pointed maps. -/
noncomputable def SplitHom.comp {X₃ : C} {p₃ : X₃ ⟶ B} (f : SplitHom p₁ p₂) (f' : SplitHom p₂ p₃) :
    SplitHom p₁ p₃ where
  hom := f.hom ≫ f'.hom

lemma smashMap_id : smashMap (SplitHom.id p₁) (SplitHom.id q₁) = 𝟙 _ := by
  apply coprod.hom_ext
  · rw [smashMap, coprod.inl_desc, Category.comp_id]
  · rw [smashMap, coprod.inr_desc, Category.comp_id]
    have : splitProdMap (SplitHom.id p₁) (SplitHom.id q₁) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [SplitHom.id]
    rw [this, Category.id_comp, smashSec_smashQ]

lemma smashMap_comp {X₃ Y₃ : C} {p₃ : X₃ ⟶ B} {q₃ : Y₃ ⟶ B} (f' : SplitHom p₂ p₃)
    (g' : SplitHom q₂ q₃) :
    smashMap (f.comp f') (g.comp g') = smashMap f g ≫ smashMap f' g' := by
  apply coprod.hom_ext
  · rw [smashMap, coprod.inl_desc, ← Category.assoc, smashMap_inl, smashMap_inl]
  · rw [smashMap, coprod.inr_desc, smashMap, coprod.inr_desc_assoc, Category.assoc,
      Category.assoc, smashQ_smashMap]
    have : splitProdMap (f.comp f') (g.comp g') = splitProdMap f g ≫ splitProdMap f' g' := by
      apply pullback.hom_ext <;> simp [SplitHom.comp]
    rw [this, Category.assoc]

end functor

end StableAdams.AlgebraicPermutativeCategories

module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Elementwise
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory MonoidalCategory

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem tensor_append_left_unit {C : Type*} [Category C] [MonoidalCategory C]
    {A B U T : C} (i : A ⟶ B) (ε : 𝟙_ C ⟶ U) (t : U ⊗ B ⟶ T)
    (v : B ≅ T) (h : (ε ▷ B) ≫ t ≫ v.inv = (λ_ B).hom) :
    (λ_ A).inv ≫ (ε ⊗ₘ i) ≫ t = i ≫ v.hom := by
  have ht : (ε ▷ B) ≫ t = (λ_ B).hom ≫ v.hom := by
    have he := congrArg (· ≫ v.hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using he
  rw [leftUnitor_inv_comp_tensorHom_assoc, ht, Iso.inv_hom_id_assoc]

theorem tensor_append_cons {C : Type*} [Category C] [MonoidalCategory C]
    {A B₀ C₀ B D E W Z T : C} (m : W ⟶ B₀ ⊗ C₀)
    (i : B₀ ⟶ B) (j : C₀ ⟶ D) (k : W ⟶ E)
    (t : B ⊗ D ⟶ Z) (d : E ⟶ Z) (u : A ⊗ B ⟶ T)
    {U V : C} (v : T ⊗ D ⟶ U) (x : A ⊗ Z ⟶ V) (y : V ⟶ U)
    (h : m ≫ (i ⊗ₘ j) ≫ t = k ≫ d)
    (hα : (α_ A B D).inv ≫ u ▷ D ≫ v = A ◁ t ≫ x ≫ y) :
    A ◁ m ≫ (α_ A B₀ C₀).inv ≫ ((A ◁ i ≫ u) ⊗ₘ j) ≫ v =
      A ◁ k ≫ A ◁ d ≫ x ≫ y := by
  have ht : ((A ◁ i ≫ u) ⊗ₘ j) = ((A ◁ i) ⊗ₘ j) ≫ u ▷ D := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have hn : (α_ A B₀ C₀).inv ≫ ((A ◁ i) ⊗ₘ j) =
      A ◁ (i ⊗ₘ j) ≫ (α_ A B D).inv := by
    rw [← id_tensorHom, ← id_tensorHom, associator_inv_naturality]
  have hp : A ◁ m ≫ A ◁ (i ⊗ₘ j) ≫ A ◁ t = A ◁ k ≫ A ◁ d := by
    simpa only [whiskerLeft_comp] using congrArg (A ◁ ·) h
  rw [ht]
  simp only [Category.assoc, reassoc_of% hn, hα]
  exact (by simpa only [Category.assoc] using congrArg (· ≫ x ≫ y) hp)

end StableAdams.EvenPicardSpectrum.MayRectification

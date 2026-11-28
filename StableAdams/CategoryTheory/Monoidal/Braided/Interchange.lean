module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.Braided.ShuffleCoherence

@[expose] public section

/-!
# Interchange `tensorμ` in a symmetric monoidal category

Two coherence identities for the interchange `tensorμ`, derived from ordered shuffle coherence:
its compatibility with the braiding and its co-associativity along a splitting of the column
index. They are the ingredients of the tensor product of May families.
-/

open CategoryTheory MonoidalCategory StableAdams.SectionedFibrationClassification.Shuffle
namespace StableAdams.SectionedFibrationClassification

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- `tensorμ` intertwines the braiding of the two columns with the braidings of the rows. -/
theorem tensorμ_comp_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  obtain ⟨e, he⟩ := wordFam_eq_of_act_range_eq (id : C → C) [X₁, X₂, Y₁, Y₂]
    (w := [1, 1, 0, 2, 1]) (w' := [0, 2, 1])
    (by exact (by decide : act [1, 1, 0, 2, 1] (List.range 4) = act [0, 2, 1] (List.range 4)))
  have key : ∀ (W W' : X₁ ⊗ (X₂ ⊗ (Y₁ ⊗ (Y₂ ⊗ 𝟙_ C))) ⟶ X₂ ⊗ (Y₂ ⊗ (X₁ ⊗ (Y₁ ⊗ 𝟙_ C)))),
      W = wordFam id [1, 1, 0, 2, 1] [X₁, X₂, Y₁, Y₂] → W' = wordFam id [0, 2, 1] [X₁, X₂, Y₁, Y₂] →
      tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
        ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
    intro W W' hW hW'
    have hWW : W = W' := by
      rw [hW, hW', ← he, show eqToHom (congrArg (tensorFam id) e) = 𝟙 _ from eqToHom_refl _ _]
      exact (Category.comp_id _).symm
    have hL : tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom = 𝟙 _ ⊗≫ W ⊗≫ 𝟙 _ := by
      rw [hW]
      simp only [wordFam, swapFam, swapAt, tensorμ, id, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    have hR : ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ = 𝟙 _ ⊗≫ W' ⊗≫ 𝟙 _ := by
      rw [hW']
      simp only [wordFam, swapFam, swapAt, tensorμ, id, tensorHom_def]
      monoidal
    rw [hL, hR, hWW]
  exact key _ _ rfl rfl

/-- Co-associativity of `tensorμ` along a splitting of the column index. -/
theorem tensorμ_coassoc (aR aS aT bR bS bT : C) :
    tensorμ (aR ⊗ aS) aT (bR ⊗ bS) bT ≫ (tensorμ aR aS bR bS ▷ (aT ⊗ bT)) =
      ((α_ aR aS aT).hom ⊗ₘ (α_ bR bS bT).hom) ≫ tensorμ aR (aS ⊗ aT) bR (bS ⊗ bT) ≫
        ((aR ⊗ bR) ◁ tensorμ aS aT bS bT) ≫ (α_ (aR ⊗ bR) (aS ⊗ bS) (aT ⊗ bT)).inv := by
  obtain ⟨e, he⟩ := wordFam_eq_of_act_range_eq (id : C → C) [aR, aS, aT, bR, bS, bT]
    (w := [2, 3, 1]) (w' := [2, 1, 3])
    (by exact (by decide : act [2, 3, 1] (List.range 6) = act [2, 1, 3] (List.range 6)))
  have key : ∀ (W W' : aR ⊗ (aS ⊗ (aT ⊗ (bR ⊗ (bS ⊗ (bT ⊗ 𝟙_ C))))) ⟶
        aR ⊗ (bR ⊗ (aS ⊗ (bS ⊗ (aT ⊗ (bT ⊗ 𝟙_ C)))))),
      W = wordFam id [2, 3, 1] [aR, aS, aT, bR, bS, bT] →
      W' = wordFam id [2, 1, 3] [aR, aS, aT, bR, bS, bT] →
      tensorμ (aR ⊗ aS) aT (bR ⊗ bS) bT ≫ (tensorμ aR aS bR bS ▷ (aT ⊗ bT)) =
        ((α_ aR aS aT).hom ⊗ₘ (α_ bR bS bT).hom) ≫ tensorμ aR (aS ⊗ aT) bR (bS ⊗ bT) ≫
          ((aR ⊗ bR) ◁ tensorμ aS aT bS bT) ≫ (α_ (aR ⊗ bR) (aS ⊗ bS) (aT ⊗ bT)).inv := by
    intro W W' hW hW'
    have hWW : W = W' := by
      rw [hW, hW', ← he, show eqToHom (congrArg (tensorFam id) e) = 𝟙 _ from eqToHom_refl _ _]
      exact (Category.comp_id _).symm
    have hL : tensorμ (aR ⊗ aS) aT (bR ⊗ bS) bT ≫ (tensorμ aR aS bR bS ▷ (aT ⊗ bT)) =
        𝟙 _ ⊗≫ W ⊗≫ 𝟙 _ := by
      rw [hW]
      simp only [wordFam, swapFam, swapAt, tensorμ, id, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    have hR : ((α_ aR aS aT).hom ⊗ₘ (α_ bR bS bT).hom) ≫ tensorμ aR (aS ⊗ aT) bR (bS ⊗ bT) ≫
          ((aR ⊗ bR) ◁ tensorμ aS aT bS bT) ≫ (α_ (aR ⊗ bR) (aS ⊗ bS) (aT ⊗ bT)).inv =
        𝟙 _ ⊗≫ W' ⊗≫ 𝟙 _ := by
      rw [hW']
      simp only [wordFam, swapFam, swapAt, tensorμ, id, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    rw [hL, hR, hWW]
  exact key _ _ rfl rfl

/-- `tensorμ` intertwines the braiding of the two rows with the braidings of the columns. -/
theorem tensorμ_comp_braiding_rows (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
  obtain ⟨e, he⟩ := wordFam_eq_of_act_range_eq (id : C → C) [X₁, X₂, Y₁, Y₂]
    (w := [1, 0, 2]) (w' := [1, 0, 2, 1, 1])
    (by exact (by decide : act [1, 0, 2] (List.range 4) = act [1, 0, 2, 1, 1] (List.range 4)))
  have key : ∀ (W W' : X₁ ⊗ (X₂ ⊗ (Y₁ ⊗ (Y₂ ⊗ 𝟙_ C))) ⟶ Y₁ ⊗ (X₁ ⊗ (Y₂ ⊗ (X₂ ⊗ 𝟙_ C)))),
      W = wordFam id [1, 0, 2] [X₁, X₂, Y₁, Y₂] → W' = wordFam id [1, 0, 2, 1, 1] [X₁, X₂, Y₁, Y₂] →
      tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
        (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
    intro W W' hW hW'
    have hWW : W = W' := by
      rw [hW, hW', ← he, show eqToHom (congrArg (tensorFam id) e) = 𝟙 _ from eqToHom_refl _ _]
      exact (Category.comp_id _).symm
    have hL : tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) = 𝟙 _ ⊗≫ W ⊗≫ 𝟙 _ := by
      rw [hW]
      simp only [wordFam, swapFam, swapAt, tensorμ, id, tensorHom_def]
      monoidal
    have hR : (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ = 𝟙 _ ⊗≫ W' ⊗≫ 𝟙 _ := by
      rw [hW']
      simp only [wordFam, swapFam, swapAt, tensorμ, id, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    rw [hL, hR, hWW]
  exact key _ _ rfl rfl

end StableAdams.SectionedFibrationClassification

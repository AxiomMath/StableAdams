module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Braiding
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Associativity of the free-module comparison

For a commutative monoid `R` in a symmetric monoidal category and the comparison
`cmpF X Y : R⊙X ∧_R R⊙Y ≅ R⊙(X ⊗ Y)`:

* **`GenFree.assoc_cmpF`**: `(cmpF X Y ▷ R⊙W) ≫ cmpF (X⊗Y) W ≫ R⊙α = α ≫ (R⊙X ◁ cmpF Y W) ≫ cmpF X (Y⊗W)`
  (Topology `relπ_associator_hom`, `relπ_whiskerLeft/Right`, `fU_comp_hom`,
  `fU_comparison_inv`, `freeRel_hom_ext`).
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssocSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp

namespace GenFree

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open StableAdams.ConnectiveComplexKTheory.SymStab.GenFree in
lemma fU_cmpF_inv (X Y : C) :
    fU R (X ⊗ Y) ≫ (FreeBraidSp.GenFree.cmpF R X Y).inv.hom =
      (fU R X ⊗ₘ fU R Y) ≫ relπ R (freeModule R X) (freeModule R Y) := by
  rw [Iso.trans_inv, Mod.comp_hom']
  exact fU_comparison_inv R X Y

open StableAdams.ConnectiveComplexKTheory.SymStab.GenFree in
/-- **Associativity of the free-module comparison.** -/
theorem assoc_cmpF (X Y W : C) :
    ((FreeBraidSp.GenFree.cmpF R X Y).hom ▷ freeModule R W) ≫
        (FreeBraidSp.GenFree.cmpF R (X ⊗ Y) W).hom ≫ (freeModuleFunctor R).map (α_ X Y W).hom =
      (α_ _ _ _).hom ≫ (freeModule R X ◁ (FreeBraidSp.GenFree.cmpF R Y W).hom) ≫
        (FreeBraidSp.GenFree.cmpF R X (Y ⊗ W)).hom := by
  apply (cancel_epi ((FreeBraidSp.GenFree.cmpF R X Y).inv ▷ freeModule R W)).1
  simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  apply freeRel_hom_ext R (X ⊗ Y) W
  have hL : (fU R (X ⊗ Y) ⊗ₘ fU R W) ≫ relπ R (freeModule R (X ⊗ Y)) (freeModule R W) ≫
      ((FreeBraidSp.GenFree.cmpF R (X ⊗ Y) W).hom ≫ (freeModuleFunctor R).map (α_ X Y W).hom).hom =
      (α_ X Y W).hom ≫ fU R (X ⊗ (Y ⊗ W)) := by
    erw [Mod.comp_hom']
    rw [← Category.assoc (relπ R _ _), ← Category.assoc, FreeBraidSp.GenFree.fU_comp_hom]
    exact FreeBraidSp.GenFree.fU_nat R (α_ X Y W).hom
  refine hL.trans ?_
  symm
  erw [Mod.comp_hom', Mod.comp_hom', Mod.comp_hom']
  rw [relπ_whiskerRight_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    fU_cmpF_inv, ← Category.comp_id (fU R W), ← tensorHom_comp_tensorHom, tensorHom_id, Category.assoc]
  have h1 := relπ_associator_hom_assoc R (freeModule R X) (freeModule R Y) (freeModule R W)
    ((freeModule R X ◁ (FreeBraidSp.GenFree.cmpF R Y W).hom).hom ≫
      (FreeBraidSp.GenFree.cmpF R X (Y ⊗ W)).hom.hom)
  have h2 := relπ_whiskerLeft_assoc R (freeModule R X) (FreeBraidSp.GenFree.cmpF R Y W).hom
    (FreeBraidSp.GenFree.cmpF R X (Y ⊗ W)).hom.hom
  have h3 := FreeBraidSp.GenFree.fU_comp_hom R Y W
  have h4 := FreeBraidSp.GenFree.fU_comp_hom R X (Y ⊗ W)
  have k1 : ((fU R X ⊗ₘ fU R Y) ⊗ₘ fU R W) ≫ (α_ (R ⊗ X) (R ⊗ Y) (R ⊗ W)).hom ≫
      (R ⊗ X) ◁ relπ R (freeModule R Y) (freeModule R W) ≫
        (R ⊗ X) ◁ (FreeBraidSp.GenFree.cmpF R Y W).hom.hom ≫
          relπ R (freeModule R X) (freeModule R (Y ⊗ W)) ≫
            (FreeBraidSp.GenFree.cmpF R X (Y ⊗ W)).hom.hom = (α_ X Y W).hom ≫ fU R (X ⊗ (Y ⊗ W)) := by
    rw [← Category.assoc, associator_naturality, Category.assoc, ← id_tensorHom, ← id_tensorHom]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id,
      Category.assoc, h3, h4]
  exact (congrArg (((fU R X ⊗ₘ fU R Y) ⊗ₘ fU R W) ≫ ·)
    (h1.trans (congrArg ((α_ _ _ _).hom ≫ (R ⊗ X) ◁ relπ R (freeModule R Y) (freeModule R W) ≫ ·) h2))).trans k1

end GenFree

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeAssocSp

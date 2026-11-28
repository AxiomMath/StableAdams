module

public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import StableAdams.CategoryTheory.Monoidal.Mod.RightTensor
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Relative tensor with a free module (generic support)
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory

set_option linter.unusedSectionVars false

namespace StableAdams.SectionedFibrationClassification.SymSp.RelSmash

open ModLim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (R : C) [MonObj R] [IsCommMonObj R]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable (M : Mod C R) (Y : C)

/-- The right action `M ⊗ R ⟶ M` through the symmetry. -/
noncomputable abbrev ρM : M.X ⊗ R ⟶ M.X := (β_ M.X R).hom ≫ sm R M.X

lemma ρM_one : M.X ◁ η ≫ ρM R M = (ρ_ M.X).hom := (bimodObj R M).actRight_one

lemma ρM_assoc : M.X ◁ μ ≫ ρM R M = (α_ M.X R R).inv ≫ ρM R M ▷ R ≫ ρM R M :=
  (bimodObj R M).right_assoc

lemma ρM_middle : sm R M.X ▷ R ≫ ρM R M = (α_ R M.X R).hom ≫ R ◁ ρM R M ≫ sm R M.X :=
  (bimodObj R M).middle_assoc

/-- `m ⊗ (r ⊗ y) ↦ (m · r) ⊗ y`. -/
noncomputable abbrev relFreeK : M.X ⊗ (R ⊗ Y) ⟶ M.X ⊗ Y := (α_ M.X R Y).inv ≫ ρM R M ▷ Y

/-- The action of the free module `R ⊗ Y`. -/
noncomputable abbrev smF : R ⊗ (freeModule R Y).X ⟶ (freeModule R Y).X :=
  @sm _ _ _ R _ (freeModule R Y).X (freeModule R Y).mod

lemma sm_freeModule : smF R Y = (α_ R R Y).inv ≫ μ ▷ Y := rfl

lemma relFreeK_balanced :
    ((β_ M.X R).hom ≫ sm R M.X) ▷ (freeModule R Y).X ≫ relFreeK R M Y =
      (α_ M.X R (freeModule R Y).X).hom ≫ M.X ◁ smF R Y ≫ relFreeK R M Y := by
  rw [sm_freeModule]
  have e := ρM_assoc R M
  calc _ = (α_ (M.X ⊗ R) R Y).inv ≫ (ρM R M ▷ R ≫ ρM R M) ▷ Y := by monoidal
    _ = (α_ M.X R (R ⊗ Y)).hom ≫ M.X ◁ (α_ R R Y).inv ≫ (α_ M.X (R ⊗ R) Y).inv ≫
          (M.X ◁ μ ≫ ρM R M) ▷ Y := by rw [e]; monoidal
    _ = _ := by monoidal

/-- The descended map `M ⊗_R (R ⊗ Y) ⟶ M ⊗ Y`. -/
noncomputable def relFreeDesc : (relTensor R M (freeModule R Y)).X ⟶ M.X ⊗ Y :=
  relDesc R (E := M) (D := freeModule R Y) (T := M.X ⊗ Y) (relFreeK R M Y)
    (relFreeK_balanced R M Y)

@[reassoc (attr := simp)]
lemma relπ_relFreeDesc : relπ R M (freeModule R Y) ≫ relFreeDesc R M Y = relFreeK R M Y :=
  relπ_relDesc R (E := M) (D := freeModule R Y) (T := M.X ⊗ Y) (relFreeK R M Y)
    (relFreeK_balanced R M Y)

lemma relFreeDesc_lin :
    sm R (relTensor R M (freeModule R Y)).X ≫ relFreeDesc R M Y =
      R ◁ relFreeDesc R M Y ≫ (α_ R M.X Y).inv ≫ sm R M.X ▷ Y := by
  refine (cancel_epi (R ◁ relπ R M (freeModule R Y))).1 ?_
  rw [whiskerLeft_relπ_sm_assoc, relπ_relFreeDesc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    relπ_relFreeDesc]
  have e := ρM_middle R M
  calc _ = (α_ R M.X (R ⊗ Y)).inv ≫ (α_ (R ⊗ M.X) R Y).inv ≫
        (sm R M.X ▷ R ≫ ρM R M) ▷ Y := by monoidal
    _ = (α_ R M.X (R ⊗ Y)).inv ≫ (α_ (R ⊗ M.X) R Y).inv ≫
        ((α_ R M.X R).hom ≫ R ◁ ρM R M ≫ sm R M.X) ▷ Y := by rw [e]
    _ = _ := by monoidal

/-- The forward map `M ⊗_R (R ⊗ Y) ⟶ M ⊗ Y`. -/
noncomputable def relFreeHom : M ⊗ freeModule R Y ⟶ rtMod R M Y :=
  homMk R (relFreeDesc R M Y) (relFreeDesc_lin R M Y)

@[reassoc (attr := simp)]
lemma relπ_relFreeHom :
    relπ R M (freeModule R Y) ≫ (relFreeHom R M Y).hom = relFreeK R M Y :=
  relπ_relFreeDesc R M Y

lemma relFreeInv_aux' (N : Mod C R) (u : Y ⟶ N.X) :
    ((α_ R M.X Y).inv ≫ sm R M.X ▷ Y) ≫ M.X ◁ u ≫ relπ R M N =
      R ◁ (M.X ◁ u ≫ relπ R M N) ≫ sm R (relTensor R M N).X := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_relπ_sm,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [Category.assoc]

lemma relFreeInv_aux :
    ((α_ R M.X Y).inv ≫ sm R M.X ▷ Y) ≫ M.X ◁ ((λ_ Y).inv ≫ η ▷ Y) ≫ relπ R M (freeModule R Y) =
      R ◁ (M.X ◁ ((λ_ Y).inv ≫ η ▷ Y) ≫ relπ R M (freeModule R Y)) ≫
        sm R (relTensor R M (freeModule R Y)).X :=
  relFreeInv_aux' R M Y (freeModule R Y) ((λ_ Y).inv ≫ η ▷ Y)

/-- `m ⊗ y ↦ m ⊗ (1 ⊗ y)`. -/
noncomputable def relFreeInv : rtMod R M Y ⟶ M ⊗ freeModule R Y :=
  homMk R (M.X ◁ ((λ_ Y).inv ≫ η ▷ Y) ≫ relπ R M (freeModule R Y)) (relFreeInv_aux R M Y)

@[simp] lemma relFreeInv_hom :
    (relFreeInv R M Y).hom = M.X ◁ ((λ_ Y).inv ≫ η ▷ Y) ≫ relπ R M (freeModule R Y) := rfl

lemma relFree_key1' (u : Y ⟶ R ⊗ Y) (e : R ◁ u ≫ smF R Y = 𝟙 _) :
    relFreeK R M Y ≫ M.X ◁ u ≫ relπ R M (freeModule R Y) = relπ R M (freeModule R Y) := by
  rw [relFreeK, Category.assoc, ← whisker_exchange_assoc,
    show ρM R M ▷ (R ⊗ Y) ≫ relπ R M (freeModule R Y) = _ from relπ_condition R M (freeModule R Y),
    associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, e, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

lemma relFree_key1 :
    relFreeK R M Y ≫ M.X ◁ ((λ_ Y).inv ≫ η ▷ Y) ≫ relπ R M (freeModule R Y) =
      relπ R M (freeModule R Y) := by
  refine relFree_key1' R M Y _ ?_
  rw [sm_freeModule]
  calc _ = ((ρ_ R).inv ≫ R ◁ η ≫ μ) ▷ Y := by monoidal
    _ = 𝟙 _ := by rw [MonObj.mul_one]; simp

lemma relFree_key2 :
    (M.X ◁ ((λ_ Y).inv ≫ η ▷ Y) ≫ relπ R M (freeModule R Y)) ≫ (relFreeHom R M Y).hom =
      𝟙 (M.X ⊗ Y) := by
  rw [Category.assoc, relπ_relFreeHom, relFreeK]
  calc _ = ((ρ_ M.X).inv ≫ M.X ◁ η ≫ ρM R M) ▷ Y := by monoidal
    _ = 𝟙 _ := by rw [ρM_one]; simp

/-- **`M ⊗_R (R ⊗ Y) ≅ M ⊗ Y`** as modules. -/
noncomputable def relFreeIso : M ⊗ freeModule R Y ≅ rtMod R M Y where
  hom := relFreeHom R M Y
  inv := relFreeInv R M Y
  hom_inv_id := by
    refine Mod.hom_ext _ _ (relπ_hom_ext R ?_)
    change relπ R M (freeModule R Y) ≫ (relFreeHom R M Y).hom ≫ (relFreeInv R M Y).hom =
      relπ R M (freeModule R Y) ≫ 𝟙 _
    rw [relπ_relFreeHom_assoc]
    exact (relFree_key1 R M Y).trans (Category.comp_id _).symm
  inv_hom_id := Mod.hom_ext _ _ (relFree_key2 R M Y)

@[simp] lemma relFreeIso_hom_hom : (relFreeIso R M Y).hom.hom = (relFreeHom R M Y).hom := rfl

end StableAdams.SectionedFibrationClassification.SymSp.RelSmash

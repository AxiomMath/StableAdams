module

public import StableAdams.CategoryTheory.Monoidal.Mod.Limits
public import StableAdams.CategoryTheory.Monoidal.Mod.FreeModule
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Right tensors of modules (generic support)
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace StableAdams.SectionedFibrationClassification.SymSp.ModLim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The module structure on `M ⊗ Y`. -/
@[instance_reducible]
def rtModObj (M : C) [ModObj A M] (Y : C) : ModObj A (M ⊗ Y) where
  smul := (α_ A M Y).inv ≫ sm A M ▷ Y
  one_smul := by
    change η ▷ (M ⊗ Y) ≫ (α_ A M Y).inv ≫ sm A M ▷ Y = (λ_ (M ⊗ Y)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, one_sm]
    monoidal
  mul_smul := by
    change μ ▷ (M ⊗ Y) ≫ (α_ A M Y).inv ≫ sm A M ▷ Y =
      (α_ A A (M ⊗ Y)).hom ≫ A ◁ ((α_ A M Y).inv ≫ sm A M ▷ Y) ≫ (α_ A M Y).inv ≫ sm A M ▷ Y
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, mul_sm]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc]
    have key : (α_ (A ⊗ A) M Y).inv ≫ (α_ A A M).hom ▷ Y =
        (α_ A A (M ⊗ Y)).hom ≫ A ◁ (α_ A M Y).inv ≫ (α_ A (A ⊗ M) Y).inv := by monoidal
    rw [reassoc_of% key]

lemma rtModObj_smul (M : C) [ModObj A M] (Y : C) :
    (rtModObj A M Y).smul = (α_ A M Y).inv ≫ sm A M ▷ Y := rfl

/-- The module `M ⊗ Y`. -/
def rtMod (M : Mod C A) (Y : C) : Mod C A :=
  letI := rtModObj A M.X Y
  ⟨M.X ⊗ Y⟩

lemma rtMod_X (M : Mod C A) (Y : C) : (rtMod A M Y).X = M.X ⊗ Y := rfl

lemma rtMod_sm (M : Mod C A) (Y : C) :
    sm A (rtMod A M Y).X = (α_ A M.X Y).inv ≫ sm A M.X ▷ Y := rfl

/-- `f ▷ Y` as a module map. -/
def rtModMapLeft {M N : Mod C A} (f : M ⟶ N) (Y : C) : rtMod A M Y ⟶ rtMod A N Y :=
  homMk A (f.hom ▷ Y) (by
    have e : ((α_ A M.X Y).inv ≫ sm A M.X ▷ Y) ≫ f.hom ▷ Y =
        A ◁ (f.hom ▷ Y) ≫ (α_ A N.X Y).inv ≫ sm A N.X ▷ Y := by
      rw [Category.assoc, ← comp_whiskerRight, hom_sm A f, comp_whiskerRight,
        associator_inv_naturality_middle_assoc]
    exact e)

/-- `M ◁ g` as a module map. -/
def rtModMapRight (M : Mod C A) {Y Y' : C} (g : Y ⟶ Y') : rtMod A M Y ⟶ rtMod A M Y' :=
  homMk A (M.X ◁ g) (by
    have e : ((α_ A M.X Y).inv ≫ sm A M.X ▷ Y) ≫ M.X ◁ g =
        A ◁ (M.X ◁ g) ≫ (α_ A M.X Y').inv ≫ sm A M.X ▷ Y' := by
      rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
    exact e)

/-- The bifunctor `(M, Y) ↦ M ⊗ Y`. -/
def rtModFunctor : Mod C A ⥤ C ⥤ Mod C A where
  obj M :=
    { obj Y := rtMod A M Y
      map g := rtModMapRight A M g
      map_id Y := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id _ _)
      map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp _ _ _) }
  map f :=
    { app Y := rtModMapLeft A f Y
      naturality Y Y' g := Mod.hom_ext _ _ (whisker_exchange _ _) }
  map_id M := by
    ext Y : 2
    exact Mod.hom_ext _ _ (MonoidalCategory.id_whiskerRight _ _)
  map_comp f g := by
    ext Y : 2
    exact Mod.hom_ext _ _ (comp_whiskerRight _ _ _)

@[simp] lemma rtModFunctor_obj_obj (M : Mod C A) (Y : C) :
    ((rtModFunctor A).obj M).obj Y = rtMod A M Y := rfl

@[simp] lemma rtModFunctor_map_app_hom {M N : Mod C A} (f : M ⟶ N) (Y : C) :
    (((rtModFunctor A).map f).app Y).hom = f.hom ▷ Y := rfl

@[simp] lemma rtModFunctor_obj_map_hom (M : Mod C A) {Y Y' : C} (g : Y ⟶ Y') :
    (((rtModFunctor A).obj M).map g).hom = M.X ◁ g := rfl

/-- The associator `(A ⊗ X) ⊗ Y ≅ A ⊗ (X ⊗ Y)` is an isomorphism of modules from the right tensor
of the free module to the free module. -/
def freeRtModIso (X Y : C) : rtMod A (freeModule A X) Y ≅ freeModule A (X ⊗ Y) where
  hom := homMk A (α_ A X Y).hom (by
    change ((α_ A (A ⊗ X) Y).inv ≫ ((α_ A A X).inv ≫ μ ▷ X) ▷ Y) ≫ (α_ A X Y).hom =
      A ◁ (α_ A X Y).hom ≫ (α_ A A (X ⊗ Y)).inv ≫ μ ▷ (X ⊗ Y)
    monoidal)
  inv := homMk A (α_ A X Y).inv (by
    change ((α_ A A (X ⊗ Y)).inv ≫ μ ▷ (X ⊗ Y)) ≫ (α_ A X Y).inv =
      A ◁ (α_ A X Y).inv ≫ (α_ A (A ⊗ X) Y).inv ≫ ((α_ A A X).inv ≫ μ ▷ X) ▷ Y
    monoidal)
  hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
  inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _)

/-- The associator `(M ⊗ Y) ⊗ Y' ≅ M ⊗ (Y ⊗ Y')` is an isomorphism of modules. -/
def rtModAssocIso (M : Mod C A) (Y Y' : C) :
    rtMod A (rtMod A M Y) Y' ≅ rtMod A M (Y ⊗ Y') where
  hom := homMk A (α_ M.X Y Y').hom (by
    have e : ((α_ A (M.X ⊗ Y) Y').inv ≫ ((α_ A M.X Y).inv ≫ sm A M.X ▷ Y) ▷ Y') ≫
        (α_ M.X Y Y').hom = A ◁ (α_ M.X Y Y').hom ≫ (α_ A M.X (Y ⊗ Y')).inv ≫ sm A M.X ▷ (Y ⊗ Y') := by
      monoidal
    exact e)
  inv := homMk A (α_ M.X Y Y').inv (by
    have e : ((α_ A M.X (Y ⊗ Y')).inv ≫ sm A M.X ▷ (Y ⊗ Y')) ≫ (α_ M.X Y Y').inv =
        A ◁ (α_ M.X Y Y').inv ≫ (α_ A (M.X ⊗ Y) Y').inv ≫ ((α_ A M.X Y).inv ≫ sm A M.X ▷ Y) ▷ Y' := by
      monoidal
    exact e)
  hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
  inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _)

/-- The right unitor `M ⊗ 𝟙 ≅ M` is an isomorphism of modules. -/
def rtModUnitIso (M : Mod C A) : rtMod A M (𝟙_ C) ≅ M where
  hom := homMk A (ρ_ M.X).hom (by
    have e : ((α_ A M.X (𝟙_ C)).inv ≫ sm A M.X ▷ 𝟙_ C) ≫ (ρ_ M.X).hom =
        A ◁ (ρ_ M.X).hom ≫ sm A M.X := by
      rw [Category.assoc, rightUnitor_naturality]
      monoidal
    exact e)
  inv := homMk A (ρ_ M.X).inv (by
    have e : sm A M.X ≫ (ρ_ M.X).inv =
        A ◁ (ρ_ M.X).inv ≫ (α_ A M.X (𝟙_ C)).inv ≫ sm A M.X ▷ 𝟙_ C := by
      rw [rightUnitor_inv_naturality]
      monoidal
    exact e)
  hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
  inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _)

end StableAdams.SectionedFibrationClassification.SymSp.ModLim

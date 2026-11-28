module

public import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Free modules over a monoid object (generic support)
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace StableAdams.SectionedFibrationClassification.SymSp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The free module structure on `A ⊗ X`. -/
@[reducible]
def freeModObj (X : C) : ModObj A (A ⊗ X) where
  smul := (α_ A A X).inv ≫ μ ▷ X
  one_smul := by
    change η ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ ▷ X = (λ_ (A ⊗ X)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, one_mul,
      leftUnitor_whiskerRight, Iso.inv_hom_id_assoc]
  mul_smul := by
    change μ ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ ▷ X =
      (α_ A A (A ⊗ X)).hom ≫ A ◁ ((α_ A A X).inv ≫ μ ▷ X) ≫ (α_ A A X).inv ≫ μ ▷ X
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
    monoidal

lemma freeModObj_smul (X : C) :
    (freeModObj A X).smul = (α_ A A X).inv ≫ μ ▷ X := rfl

/-- The free module `A ⊗ X`. -/
abbrev freeModule (X : C) : Mod C A :=
  letI := freeModObj A X
  ⟨A ⊗ X⟩

lemma freeModule_X (X : C) : (freeModule A X).X = A ⊗ X := rfl

/-- The free-module functor `X ↦ A ⊗ X`. -/
def freeModuleFunctor : C ⥤ Mod C A where
  obj X := freeModule A X
  map {X Y} f :=
    letI := freeModObj A X
    letI := freeModObj A Y
    Mod.Hom.mk' (M := freeModule A X) (N := freeModule A Y) (A ◁ f) (by
      change ((α_ A A X).inv ≫ μ ▷ X) ≫ A ◁ f = A ◁ (A ◁ f) ≫ (α_ A A Y).inv ≫ μ ▷ Y
      rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc])
  map_id X := by
    apply Mod.hom_ext
    exact MonoidalCategory.whiskerLeft_id _ _
  map_comp f g := by
    apply Mod.hom_ext
    exact MonoidalCategory.whiskerLeft_comp _ _ _

lemma freeModuleFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((freeModuleFunctor A).map f).hom = A ◁ f := rfl

variable {A}

/-- Module maps out of the free module correspond to maps out of the generators. -/
def freeModuleHomEquiv (X : C) (M : Mod C A) :
    (freeModule A X ⟶ M) ≃ (X ⟶ M.X) where
  toFun g := (λ_ X).inv ≫ η ▷ X ≫ g.hom
  invFun f :=
    letI := freeModObj A X
    Mod.Hom.mk' (M := freeModule A X) (N := M) (A ◁ f ≫ ModObj.smul (M := A) (X := M.X)) (by
      change ((α_ A A X).inv ≫ μ ▷ X) ≫ A ◁ f ≫ ModObj.smul (M := A) (X := M.X) =
        A ◁ (A ◁ f ≫ ModObj.smul (M := A) (X := M.X)) ≫ ModObj.smul (M := A) (X := M.X)
      have h := ModObj.mul_smul (M := A) M.X
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionAssocIso,
        selfLeftAction_actionHomRight] at h
      rw [Category.assoc, ← whisker_exchange_assoc, h, ← associator_inv_naturality_right_assoc,
        Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp_assoc])
  left_inv g := by
    apply Mod.hom_ext
    let _ := freeModObj A X
    have hg : ModObj.smul (M := A) (X := A ⊗ X) ≫ g.hom =
        A ◁ g.hom ≫ ModObj.smul (M := A) (X := M.X) := g.isModHom.smul_hom
    change A ◁ ((λ_ X).inv ≫ η ▷ X ≫ g.hom) ≫ ModObj.smul (M := A) (X := M.X) = g.hom
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, ← hg, freeModObj_smul]
    simp only [← Category.assoc]
    convert Category.id_comp g.hom using 2
    calc _ = ((ρ_ A).inv ≫ A ◁ η ≫ μ) ▷ X := by monoidal
      _ = _ := by rw [MonObj.mul_one]; simp
  right_inv f := by
    change (λ_ X).inv ≫ η ▷ X ≫ A ◁ f ≫ ModObj.smul (M := A) (X := M.X) = f
    have h := ModObj.one_smul (M := A) M.X
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at h
    rw [← whisker_exchange_assoc, h, leftUnitor_naturality, Iso.inv_hom_id_assoc]

variable (A)

/-- The free-module adjunction `A ⊗ - ⊣ forget`. -/
def freeModuleAdjunction : freeModuleFunctor A ⊣ Mod.forget (D := C) A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeModuleHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X M f g
        apply Mod.hom_ext
        change A ◁ (f ≫ g) ≫ ModObj.smul (M := A) (X := M.X) =
          A ◁ f ≫ A ◁ g ≫ ModObj.smul (M := A) (X := M.X)
        erw [MonoidalCategory.whiskerLeft_comp_assoc]
      homEquiv_naturality_right := by
        intro X M N g h
        change (λ_ X).inv ≫ η ▷ X ≫ g.hom ≫ h.hom = ((λ_ X).inv ≫ η ▷ X ≫ g.hom) ≫ h.hom
        exact (congrArg ((λ_ X).inv ≫ ·) (Category.assoc (η ▷ X) g.hom h.hom).symm).trans
          (Category.assoc _ _ _).symm }

lemma freeModuleAdjunction_unit_app (X : C) :
    (freeModuleAdjunction A).unit.app X = (λ_ X).inv ≫ η ▷ X := by
  simp only [freeModuleAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  exact congrArg ((λ_ X).inv ≫ ·) (Category.comp_id (η ▷ X))

end StableAdams.SectionedFibrationClassification.SymSp

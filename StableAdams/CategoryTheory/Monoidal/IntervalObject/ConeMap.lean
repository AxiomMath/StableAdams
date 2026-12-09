module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.CylinderMap
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Suspension
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasFiniteColimits C] [HasFiniteLimits C] [HasZeroObject C]
  [HasZeroMorphisms C]
variable (I : C) (k₀ k₁ : 𝟙_ C ⟶ I)

def coneMap {A A' : C} (f : A ⟶ A') : cone I k₁ A ⟶ cone I k₁ A' :=
  pushout.desc (f ▷ I ≫ conePath I k₁ A') (0 : 0 ⟶ cone I k₁ A') (by
    rw [← Category.assoc, tensorPoint_natural, Category.assoc, cone_one]
    simp)

@[simp, reassoc] theorem coneMap_path {A A' : C} (f : A ⟶ A') :
    conePath I k₁ A ≫ coneMap I k₁ f = f ▷ I ≫ conePath I k₁ A' :=
  pushout.inl_desc _ _ _

@[reassoc] theorem coneMap_base {A A' : C} (f : A ⟶ A') :
    coneBase I k₀ k₁ A ≫ coneMap I k₁ f = f ≫ coneBase I k₀ k₁ A' := by
  rw [coneBase, Category.assoc, coneMap_path, ← Category.assoc,
    tensorPoint_natural, Category.assoc]
  rfl

def attachedMap {A B A' B' : C} (h : A ⟶ B) (h' : A' ⟶ B')
    (f : A ⟶ A') (g : B ⟶ B') (w : h ≫ g = f ≫ h') :
    attachedCone I k₀ k₁ h ⟶ attachedCone I k₀ k₁ h' :=
  pushout.map h (coneBase I k₀ k₁ A) h' (coneBase I k₀ k₁ A')
    g (coneMap I k₁ f) f w (coneMap_base I k₀ k₁ f)

@[simp, reassoc] theorem attachedMap_base {A B A' B' : C} (h : A ⟶ B) (h' : A' ⟶ B')
    (f : A ⟶ A') (g : B ⟶ B') (w : h ≫ g = f ≫ h') :
    attachedBase I k₀ k₁ h ≫ attachedMap I k₀ k₁ h h' f g w =
      g ≫ attachedBase I k₀ k₁ h' := pushout.inl_desc _ _ _

@[simp, reassoc] theorem attachedMap_cone {A B A' B' : C} (h : A ⟶ B) (h' : A' ⟶ B')
    (f : A ⟶ A') (g : B ⟶ B') (w : h ≫ g = f ≫ h') :
    pushout.inr h (coneBase I k₀ k₁ A) ≫ attachedMap I k₀ k₁ h h' f g w =
      coneMap I k₁ f ≫ pushout.inr h' (coneBase I k₀ k₁ A') := pushout.inr_desc _ _ _

theorem attachedCollapse_natural {A B A' B' : C} (h : A ⟶ B) (h' : A' ⟶ B')
    (f : A ⟶ A') (g : B ⟶ B') (w : h ≫ g = f ≫ h') :
    attachedMap I k₀ k₁ h h' f g w ≫ attachedCollapse I k₀ k₁ h' =
      attachedCollapse I k₀ k₁ h ≫ cylinderMap I k₀ k₁ 0 0 0 0 f (𝟙 (0 : C))
        (by simp) (by simp) := by
  apply pushout.hom_ext
  · simp [attachedMap, attachedCollapse, attachedBase, cylinderMap, Category.assoc]
  · apply pushout.hom_ext
    · simp [attachedMap, attachedCollapse, coneCollapse, coneMap, conePath,
        cylinderMap, cylinderPath, suspensionPath, Category.assoc]
    · exact (isZero_zero C).eq_of_src _ _

end StableAdams.IntervalObjectMappingCone

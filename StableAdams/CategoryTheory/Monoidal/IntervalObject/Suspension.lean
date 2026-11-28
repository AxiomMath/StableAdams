module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open HasZeroObject
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasFiniteColimits C] [HasFiniteLimits C]
  [HasZeroObject C] [HasZeroMorphisms C]
variable (I : C) (k₀ k₁ : 𝟙_ C ⟶ I)

def suspension (A : C) : C := cylinder I k₀ k₁ (0 : A ⟶ (0 : C)) 0

def suspensionPath (A : C) : A ⊗ I ⟶ suspension I k₀ k₁ A :=
  cylinderPath I k₀ k₁ 0 0

@[reassoc] theorem suspension_zero (A : C) :
    tensorPoint k₀ A ≫ suspensionPath I k₀ k₁ A = 0 := by
  simpa [suspensionPath] using cylinder_zero I k₀ k₁ (0 : A ⟶ (0 : C)) 0

@[reassoc] theorem suspension_one (A : C) :
    tensorPoint k₁ A ≫ suspensionPath I k₀ k₁ A = 0 := by
  simpa [suspensionPath] using cylinder_one I k₀ k₁ (0 : A ⟶ (0 : C)) 0

def coneCollapse (A : C) : cone I k₁ A ⟶ suspension I k₀ k₁ A :=
  pushout.desc (suspensionPath I k₀ k₁ A) 0 (by rw [suspension_one, zero_comp])

@[simp, reassoc] theorem coneCollapse_path (A : C) :
    conePath I k₁ A ≫ coneCollapse I k₀ k₁ A = suspensionPath I k₀ k₁ A :=
  pushout.inl_desc _ _ _

@[simp, reassoc] theorem coneCollapse_base (A : C) :
    coneBase I k₀ k₁ A ≫ coneCollapse I k₀ k₁ A = 0 := by
  rw [coneBase, Category.assoc, coneCollapse_path, suspension_zero]

def attachedCollapse {A B : C} (h : A ⟶ B) :
    attachedCone I k₀ k₁ h ⟶ suspension I k₀ k₁ A :=
  pushout.desc 0 (coneCollapse I k₀ k₁ A) (by rw [comp_zero, coneCollapse_base])

@[simp, reassoc] theorem attachedCollapse_base {A B : C} (h : A ⟶ B) :
    attachedBase I k₀ k₁ h ≫ attachedCollapse I k₀ k₁ h = 0 :=
  pushout.inl_desc _ _ _

@[simp, reassoc] theorem attachedCollapse_path {A B : C} (h : A ⟶ B) :
    attachedPath I k₀ k₁ h ≫ attachedCollapse I k₀ k₁ h = suspensionPath I k₀ k₁ A := by
  rw [attachedPath, attachedCollapse, Category.assoc, pushout.inr_desc, coneCollapse_path]

end StableAdams.IntervalObjectMappingCone

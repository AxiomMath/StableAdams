module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.TensorPoint
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Monoidal.Mon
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

def endpointPair (A : C) : A ⨿ A ⟶ A ⊗ I :=
  coprod.desc (tensorPoint k₀ A) (tensorPoint k₁ A)

def cylinder {A B : C} (a b : A ⟶ B) : C :=
  pushout (coprod.desc a b) (endpointPair I k₀ k₁ A)

def cylinderBase {A B : C} (a b : A ⟶ B) : B ⟶ cylinder I k₀ k₁ a b :=
  pushout.inl _ _

def cylinderPath {A B : C} (a b : A ⟶ B) : A ⊗ I ⟶ cylinder I k₀ k₁ a b :=
  pushout.inr _ _

omit [BraidedCategory C] [MonoidalClosed C] [HasFiniteLimits C] [HasZeroObject C] [HasZeroMorphisms C] in
@[reassoc] theorem cylinder_zero {A B : C} (a b : A ⟶ B) :
    tensorPoint k₀ A ≫ cylinderPath I k₀ k₁ a b = a ≫ cylinderBase I k₀ k₁ a b := by
  have h := congrArg (fun f ↦ (coprod.inl : A ⟶ A ⨿ A) ≫ f)
    (pushout.condition (f := coprod.desc a b) (g := endpointPair I k₀ k₁ A))
  simpa only [endpointPair, cylinderPath, cylinderBase, ← Category.assoc, coprod.inl_desc, coprod.inr_desc] using h.symm

omit [BraidedCategory C] [MonoidalClosed C] [HasFiniteLimits C] [HasZeroObject C] [HasZeroMorphisms C] in
@[reassoc] theorem cylinder_one {A B : C} (a b : A ⟶ B) :
    tensorPoint k₁ A ≫ cylinderPath I k₀ k₁ a b = b ≫ cylinderBase I k₀ k₁ a b := by
  have h := congrArg (fun f ↦ (coprod.inr : A ⟶ A ⨿ A) ≫ f)
    (pushout.condition (f := coprod.desc a b) (g := endpointPair I k₀ k₁ A))
  simpa only [endpointPair, cylinderPath, cylinderBase, ← Category.assoc, coprod.inl_desc, coprod.inr_desc] using h.symm

def cone (A : C) : C := pushout (tensorPoint k₁ A) (0 : A ⟶ (0 : C))

def conePath (A : C) : A ⊗ I ⟶ cone I k₁ A := pushout.inl _ _

def coneBase (A : C) : A ⟶ cone I k₁ A :=
  tensorPoint k₀ A ≫ conePath I k₁ A

omit [BraidedCategory C] [MonoidalClosed C] [HasFiniteLimits C] in
@[reassoc] theorem cone_one (A : C) :
    tensorPoint k₁ A ≫ conePath I k₁ A = 0 := by
  simpa [conePath] using (pushout.condition (f := tensorPoint k₁ A) (g := (0 : A ⟶ (0 : C))))

def attachedCone {A B : C} (h : A ⟶ B) : C := pushout h (coneBase I k₀ k₁ A)

def attachedBase {A B : C} (h : A ⟶ B) : B ⟶ attachedCone I k₀ k₁ h := pushout.inl _ _

def attachedPath {A B : C} (h : A ⟶ B) : A ⊗ I ⟶ attachedCone I k₀ k₁ h :=
  conePath I k₁ A ≫ pushout.inr _ _

end StableAdams.IntervalObjectMappingCone

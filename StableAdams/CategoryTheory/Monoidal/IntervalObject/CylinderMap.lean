module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasFiniteColimits C] [HasFiniteLimits C]
variable (I : C) (k₀ k₁ : 𝟙_ C ⟶ I)

theorem tensorPoint_natural {A A' : C} (f : A ⟶ A') (k : 𝟙_ C ⟶ I) :
    tensorPoint k A ≫ f ▷ I = f ≫ tensorPoint k A' := by
  simp only [tensorPoint, Category.assoc]
  rw [whisker_exchange, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]

def cylinderMap {A B A' B' : C} (a b : A ⟶ B) (a' b' : A' ⟶ B')
    (f : A ⟶ A') (g : B ⟶ B') (ha : a ≫ g = f ≫ a') (hb : b ≫ g = f ≫ b') :
    cylinder I k₀ k₁ a b ⟶ cylinder I k₀ k₁ a' b' :=
  pushout.desc (g ≫ cylinderBase I k₀ k₁ a' b')
    (f ▷ I ≫ cylinderPath I k₀ k₁ a' b') (by
      apply coprod.hom_ext
      · simp only [coprod.inl_desc_assoc, endpointPair, Category.assoc,
          coprod.inl_desc, ← tensorPoint_natural, cylinder_zero]
        rw [← Category.assoc, ha, Category.assoc]
        rw [← Category.assoc (tensorPoint k₀ A), tensorPoint_natural, Category.assoc, cylinder_zero]
      · simp only [coprod.inr_desc_assoc, endpointPair, Category.assoc,
          coprod.inr_desc, ← tensorPoint_natural, cylinder_one]
        rw [← Category.assoc, hb, Category.assoc]
        rw [← Category.assoc (tensorPoint k₁ A), tensorPoint_natural, Category.assoc, cylinder_one])

@[simp, reassoc] theorem cylinderMap_path {A B A' B' : C}
    (a b : A ⟶ B) (a' b' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
    (ha : a ≫ g = f ≫ a') (hb : b ≫ g = f ≫ b') :
    cylinderPath I k₀ k₁ a b ≫ cylinderMap I k₀ k₁ a b a' b' f g ha hb =
      f ▷ I ≫ cylinderPath I k₀ k₁ a' b' := pushout.inr_desc _ _ _

end StableAdams.IntervalObjectMappingCone

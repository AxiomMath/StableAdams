module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.InternalHomPushout

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
noncomputable section
namespace StableAdams.IntervalObjectMappingCone
variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

def tensorPoint {K : C} (k : 𝟙_ C ⟶ K) (A : C) : A ⟶ A ⊗ K :=
  (ρ_ A).inv ≫ A ◁ k

end StableAdams.IntervalObjectMappingCone

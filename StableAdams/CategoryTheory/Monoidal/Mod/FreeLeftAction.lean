module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

universe u v w

namespace StableAdams.MonoidalStableHomotopyCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {K X : C} [MonObj K]

def freeLeftAction : K ⊗ (K ⊗ X) ⟶ K ⊗ X :=
  (α_ K K X).inv ≫ μ[K] ▷ X

def actionGenerator (b : 𝟙_ C ⟶ K ⊗ X) : K ⟶ K ⊗ X :=
  (ρ_ K).inv ≫ K ◁ b ≫ freeLeftAction

end StableAdams.MonoidalStableHomotopyCategory

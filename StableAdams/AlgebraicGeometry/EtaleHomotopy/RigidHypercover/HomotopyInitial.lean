module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.Category
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The connected-components type of an étale hypercovering

`EtaleHypercover X` is the category of étale hypercoverings of `X`: simplicial objects of `Sch/X`
whose augmentation is an étale hypercovering (Stacks 09X8). The functor
`piType X : EtaleHypercover X ⥤ SSet` sends a hypercovering `K` to the simplicial set `π₀(K_•)` of
connected components of its terms.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable (X : Scheme.{u})

variable {X}

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-! ### The connected-components type -/

variable (X) in
/-- The connected-components type of a hypercovering, `K ↦ π₀(K_•)`. -/
abbrev piType : EtaleHypercover X ⥤ SSet.{u} :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (Over.forget X ⋙ StableAdams.AlgebraicPermutativeCategories.pi0)

end StableAdams.EtaleHomotopyType

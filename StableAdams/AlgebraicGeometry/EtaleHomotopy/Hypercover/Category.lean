module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import StableAdams.CategoryTheory.Sites.Hypercover.CechAugmentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The category of étale hypercoverings

`EtaleHypercover X` is the full subcategory of simplicial objects of `Sch/X` whose augmentation is
an étale hypercovering (Stacks 09X8); morphisms are all maps of simplicial objects over `X` (no
homotopy relation is imposed here).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable (X : Scheme.{u})

/-- The étale hypercoverings of `X`, as a full subcategory of simplicial objects of `Sch/X`. -/
abbrev EtaleHypercover : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun W : SimplicialObject (Over X) =>
    IsHypercoveringAugmentation Scheme.etalePretopology (W ⋙ Over.forget X) (overAugmentation W))

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] {X}

end StableAdams.EtaleHomotopyType

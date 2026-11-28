module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

@[expose] public section

/-!
# The category of simplex occurrences

`C(S) = S.Elementsᵒᵖ`: objects `(n, σ)` with `σ ∈ Sₙ`; a morphism `(m, τ) → (n, σ)` is a monotone
`α : [m] → [n]` with `α^* σ = τ`. Distinct ordinal maps are distinct arrows.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplexOccurrence

variable (S : SSet.{u})

/-- `C(S) = S.Elementsᵒᵖ`. -/
abbrev Occ : Type u := (Functor.Elements S)ᵒᵖ

/-- The object `(n, σ)`. -/
def mk (n : SimplexCategory) (σ : S.obj (op n)) : Occ S := op (S.elementsMk (op n) σ)

variable {S}

/-- For a simplicial subset `A ⊆ S`: the full subcategory of occurrences with simplex in `A`. -/
abbrev OccIn (A : SSet.Subcomplex S) : Type u :=
  ObjectProperty.FullSubcategory fun x : Occ S => x.unop.2 ∈ A.obj x.unop.1

end StableAdams.ArithmeticFractureSquare.SimplexOccurrence

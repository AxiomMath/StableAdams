module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bisimplicial set of components of a simplicial rigid hypercovering

For a simplicial scheme `X` with locally noetherian terms and a simplicial rigid hypercovering `S`,
`bisPi0 S` is the bisimplicial set of connected components of the bisimplicial scheme
`SimplicialRigidHypercover.bisimplicial S`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace OneDescent

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)]

/-- The bisimplicial set of connected components of a simplicial rigid hypercovering. -/
abbrev bisPi0 (S : SimplicialRigidHypercover Ω X) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type u :=
  SimplicialRigidHypercover.bisimplicial S ⋙ (Functor.whiskeringRight _ _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0

variable [IsSepClosed Ω]
  (hΩ₀ : ∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌), Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
include hΩ₀

end OneDescent

end StableAdams.EtaleHomotopyType

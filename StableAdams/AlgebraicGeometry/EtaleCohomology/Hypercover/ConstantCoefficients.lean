module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochain
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.ConstantSheafSections
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.Rigid

@[expose] public section

/-!
# The simplicial set of connected components of a simplicial étale scheme

For a scheme `X` and a simplicial object `V` of the small étale site, `pi0SSet V` is the simplicial
set `[m] ↦ π₀ V_m`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {X : Scheme.{u}} (k : Type u) [Field k]

/-- The simplicial set `[m] ↦ π₀ V_m`. -/
abbrev pi0SSet (V : SimplicialObject X.Etale) : SSet.{u} :=
  V ⋙ (Scheme.Etale.forget X ⋙ Over.forget X) ⋙ StableAdams.AlgebraicPermutativeCategories.pi0

variable (V : SimplicialObject X.Etale) [∀ m : ℕ, LocallyConnectedSpace (V _⦋m⦌).left]

variable {Ω : Type u} [Field Ω] (R : RigidHypercover Ω X)

end SheafCech

end StableAdams.EtaleHomotopyType

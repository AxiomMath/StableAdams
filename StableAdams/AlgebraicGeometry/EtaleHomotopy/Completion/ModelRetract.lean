module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `RC(X)` model of the completed étale type

`ét_C(X) = holim_{P(X)} (X_ret ⋙ C)` with `P(X) = Skeleton RC(X)`, while the paper uses
`holim_{RC(X)} (X_ret ⋙ C)`. The latter is `etRC C X`, the homotopy limit over the category of
simplicial rigid covers itself.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories SimplicialRigidCover HoLim

variable {Ω : Type u} [Field Ω] (C : SSet.{u} ⥤ SSet.{u}) {X : SimplicialObject Scheme.{u}}

/-- The homotopy limit over `RC(X)` itself. -/
noncomputable abbrev etRC (X : SimplicialObject Scheme.{u}) : SSet.{u + 1} :=
  (holim (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X)).obj
    (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X ⋙ C)

end StableAdams.EtaleHomotopyType

module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular complexes of the Grassmannian stages and of the telescope

`SG n N`, `SGinf n` and `ST` are the singular simplicial sets `Sing G(n, N)`, `Sing G∞(n)` and
`Sing T`. `toSSet_map_apply` computes the singular map of a continuous map on a simplex as a
composition.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open SSet StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The stages of `G∞(n)` -/

/-- `Sing G(n, N)`. -/
abbrev SG (n N : ℕ) : SSet.{0} := TopCat.toSSet.obj (TopCat.of (Grass n N))
/-- `Sing G∞(n)`. -/
abbrev SGinf (n : ℕ) : SSet.{0} := TopCat.toSSet.obj (TopCat.of (Ginf n))
/-- `Sing T`. -/
abbrev ST : SSet.{0} := TopCat.toSSet.obj (TopCat.of Tel)

theorem toSSet_map_apply {X Y : TopCat.{0}} (g : X ⟶ Y) (U : SimplexCategoryᵒᵖ) (x : (TopCat.toSSet.obj X).obj U) :
    Y.toSSetObjEquiv U ((TopCat.toSSet.map g).app U x) = g.hom.comp (X.toSSetObjEquiv U x) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

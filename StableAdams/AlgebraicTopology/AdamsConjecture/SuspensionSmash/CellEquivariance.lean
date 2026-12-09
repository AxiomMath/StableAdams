module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The coordinate action on the suspension smash

For a locally compact Hausdorff group `G`, `smashCoordAction G n` is the coordinatewise action of
`G^n` on `S_G^{∧ n} = Smash (Susp G) v₋ n`, a name for `coordMulAction smul_vMinus`;
`smashCoordAction_smul` unfolds it to `coordSMul`.
-/

open Topology Set unitInterval StableAdams.SectionedFibrationClassification

universe u

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

variable {G : Type u} [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] {n : ℕ}

variable (G n) in
/-- The coordinate action of `G^n` on `S_G^{∧ n}` (a name for `coordMulAction smul_vMinus`,
used as a local instance in this development). -/
abbrev smashCoordAction : MulAction (Fin n → G) (Smash (Susp G) (vMinus G) n) :=
  coordMulAction (Y := Susp G) (y₀ := vMinus G) (n := n) smul_vMinus

attribute [local instance] smashCoordAction

lemma smashCoordAction_smul (h : Fin n → G) (x : Smash (Susp G) (vMinus G) n) :
    h • x = coordSMul (Y := Susp G) (y₀ := vMinus G) smul_vMinus h x := rfl

end StableAdams.ArithmeticFractureSquare.SuspensionSmash

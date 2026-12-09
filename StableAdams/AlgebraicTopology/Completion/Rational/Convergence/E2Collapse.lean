module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonad
public import StableAdams.CategoryTheory.Monad.CosimplicialResolution
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The resolution `C^•_{A_R} Y`

For a commutative ring `R` and a simplicial set `Y`, `Zr R Y` is the cosimplicial simplicial set
`resolution (simplicialMonad R) Y`.
-/

open CategoryTheory Limits Simplicial Opposite Preadditive

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

open SSet StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKCompleteness

variable (R : Type u) [CommRing R] (Y : SSet.{u}) (n : ℕ)

/-- The resolution `Z = C^•_{A_R} Y`. -/
abbrev Zr : CosimplicialObject SSet.{u} := resolution (simplicialMonad R) Y

end StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

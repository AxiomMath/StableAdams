module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `(E, N)` graded topological permutative data

`dEN` is the realized `(E, N)` graded topological permutative data,
`realizedData enBlock enGroupConds`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite
open StableAdams.AlgebraicPermutativeCategories GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- The realized `(E, N)` graded topological permutative data. -/
abbrev dEN : GradedTopData := realizedData enBlock enGroupConds

end StableAdams.ArithmeticFractureSquare.Coherent

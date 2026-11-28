module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `(D, GL)` graded topological data

`dDGL` is the realized `(D, GL)` graded topological data, `realizedData dglBlock dglGroupConds`.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories
 CategoryTheory GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- The realized `(D, GL)` data. -/
abbrev dDGL : GradedTopData := realizedData dglBlock dglGroupConds

end StableAdams.ArithmeticFractureSquare.Coherent

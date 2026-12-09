module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.AnalyticPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strictly localized analytic power in positive rank

The actual lifted realization is pointed at its marked vertex. Natural
inclusion into strict localization preserves its top homology scalar.
-/

open CategoryTheory StableAdams.SimplicialSpaceRealization StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The actual pointed positive sphere in the universe of the fracture square of Theorem 5.12. -/
abbrev analyticPositiveSphereUPt (m : ℕ) : PtSp.{1} :=
  ⟨ULift.{1} (Qk (sphTop (m + 1))), ULift.up (snBlock.ptR (m + 1))⟩

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.PointNerve

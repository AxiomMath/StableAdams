module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.GeneralSystemRigidSection

@[expose] public section

/-!
# The integral `(E, N)` and `(D, GL)` systems

`PZE` and `PZGL` are the integral `(E, N)` and `(D, GL)` systems: the graded permutative categories
underlying `sphereEN ZB` and `sphereDGL ZB`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

/-- The integral `(E, N)` system. -/
abbrev PZE : GradedPermCat (Over ZB) := (sphereEN ZB).toGradedPermCat

/-- The integral `(D, GL)` system. -/
abbrev PZGL : GradedPermCat (Over ZB) := (sphereDGL ZB).toGradedPermCat

variable (p : ℕ) [Fact p.Prime] (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

end StableAdams.ArithmeticFractureSquare.PointNerve

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate points of the realized `(E, N)` data

`ePt a s c` is the analytic point of `(E, N)` of rank `a + 1` over the simplex `s` with coordinates
`c : EPowCoord s a`, the preimage of `c` under `EPowHomeo s a`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {s : SimplexCategory} (a b : ℕ)

/-- A coordinate point of `E^{a+1}_s`, as an analytic point of `(E, N)`. -/
abbrev ePt (a : ℕ) (s : SimplexCategory) (c : EPowCoord s a) : GradedPermCat.XP PEN (a + 1) (op s) :=
  (EPowHomeo s a).symm c

end StableAdams.ArithmeticFractureSquare.Coherent

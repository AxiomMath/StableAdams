module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A square determinant from a stabilized Bott line

These are finite-dimensional matrix facts. The first column is a nonzero
vector in a rank-one projection; the other columns are standard basis vectors.
A rectangular partial isometry preserving those columns yields a square
matrix with nonzero determinant. Scaling the first column scales that
determinant by the same complex scalar.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

/-- A two-coordinate vector as a single matrix column. -/
def lineColumn (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ => u i

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

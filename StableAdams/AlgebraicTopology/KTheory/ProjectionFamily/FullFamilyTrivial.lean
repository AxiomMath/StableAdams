module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Aligned cancellation for the finite K₀ block convention

The finite projection-cycle model uses `Fin (m+k)` for a block sum, while
generic fixed-vector and cancellation lemmas use a sum index type. Reindexing
along `finSumFinEquiv` identifies them and lets the generic aligned
cancellation theorem apply to the exact full stabilizers used by K₀.
-/

noncomputable section

open scoped Matrix

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X]
variable {m n k : ℕ}

/-- A full cycle stabilizer is definitionally the constant identity family
as an ordinary direct-sum factor. -/
theorem fullFamily_eq_trivial (X : Type*) [TopologicalSpace X] (k : ℕ) :
    fullFamily X k = ProjectionFamily.trivial X (Fin k) := by
  apply ProjectionFamily.ext
  intro x
  rw [fullFamily_apply]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

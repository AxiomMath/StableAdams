module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exterior square on stable projection classes

The continuous partial-isometry theorem makes exterior square independent of
a cycle representative. This defines a (nonadditive) operation on the monoid
of stable finite projections. Its direct-sum formula is separate.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

variable {X : Type*} [TopologicalSpace X]

namespace ProjectionFamily

/-- Recovering a projection cycle after evaluation of its matrix of
continuous functions. -/
theorem toCycle_ofMatrixSection (z : KTheory.Cycle C(X, ℂ)) :
    (ofMatrixSection z.proj z.isProj).toCycle = z := by
  obtain ⟨n, P, hP⟩ := z
  exact Cycle.eq_of_proj_eq (toMatrixSection_ofMatrixSection P hP)

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

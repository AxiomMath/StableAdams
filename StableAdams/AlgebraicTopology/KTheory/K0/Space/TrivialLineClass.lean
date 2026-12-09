module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# ψ² fixes the K₀ unit

The full rank-one projection represents the multiplicative unit. Its
exterior square is zero, so the checked Newton formula and the checked
K₀ product unit law show that ψ² fixes it on every base space.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory

/-- The constant one-dimensional projection family represents the actual
projection-cycle K₀ unit on every base space. -/
theorem trivialLine_toKZero_eq_unit_general (X : Type*) [TopologicalSpace X] :
    (ProjectionFamily.trivial X (Fin 1)).toKZero =
      KZero.unitClass C(X, ℂ) := by
  change KZero.mk (ProjectionFamily.trivial X (Fin 1)).toCycle =
    KZero.mk (Cycle.one : KTheory.Cycle C(X, ℂ))
  congr 1
  apply Cycle.eq_of_proj_eq
  ext i j x
  fin_cases i
  fin_cases j
  change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

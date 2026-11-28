module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zero-size loop projector

The finite-loop winding classification is phrased in positive matrix size.
At size zero, every projection cycle is already the zero K₀ class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory HemisphereStable

/-- A projection family in a zero-dimensional matrix algebra represents
zero in projection-cycle K₀. -/
theorem ProjectionFamily.finZero_toKZero_eq_zero
    {X : Type*} [TopologicalSpace X]
    (p : ProjectionFamily X (Fin 0)) : p.toKZero = 0 := by
  have hp : p.toCycle =
      (⟨0, 0, IsStarProjection.zero _⟩ : KTheory.Cycle C(X, ℂ)) :=
    KTheory.Cycle.eq_of_proj_eq (Subsingleton.elim _ _)
  change KZero.mk p.toCycle = 0
  rw [hp]
  exact KZero.mk_zero_proj 0

/-- Any size-zero loop projector has zero reduced S² class. -/
theorem loopSphereProjection_zeroRank_reduced_zero
    (U : C(CircleOne, UnitaryMatrices 0)) :
    KZeroSpace.reducedPart bottNorth
      (loopSphereProjection (unitaryAdjointLoop U)).toKZero = 0 := by
  have hp : (loopSphereProjection (unitaryAdjointLoop U)).toKZero = 0 :=
    ProjectionFamily.finZero_toKZero_eq_zero _
  rw [hp]
  exact map_zero _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

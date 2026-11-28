module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Hom
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.PullbackTransitionIndex
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorTransitionIndex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uses of the descended transition index

The unconditional additive K₀ map acts on the actual Bott tensor projection
and on a first-factor pullback exactly as their finite transition indices do.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
variable {n : ℕ}

/-- The descended map computes the actual Bott tensor of any finite
parameter projection with the sign fixed by the positive equator coordinate. -/
theorem canonicalParametricTransitionIndexHom_positiveBottTensor
    (P : ProjectionFamily X (Fin n)) :
    canonicalParametricTransitionIndexHom positiveBottAnchor
      (positiveBottTensorFamily P).toKZero = -P.toKZero := by
  rw [canonicalParametricTransitionIndexHom_projection]
  exact positiveBottTensor_canonicalIndex_eq_neg P

/-- A genuine first-factor pullback has zero descended transition index. -/
theorem canonicalParametricTransitionIndexHom_firstPullback
    (P : ProjectionFamily X (Fin n)) :
    canonicalParametricTransitionIndexHom positiveBottAnchor
      (P.pullback (first X)).toKZero = 0 := by
  rw [canonicalParametricTransitionIndexHom_projection]
  exact firstPullback_canonicalIndex_zero P positiveBottAnchor

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

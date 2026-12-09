module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.PullbackTransitionIndex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zero normalization of the canonical parametric transition index

The zero projection over a product is the first-factor pullback of the zero
projection over the parameter space. Its canonical transition index is zero.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]

/-- The canonical transition index vanishes on the actual zero finite
projection family over a product with the metric two-sphere. -/
theorem canonicalParametricTransitionIndex_zero (n : ℕ) (z : Equator) :
    canonicalParametricTransitionIndex
      (ProjectionFamily.zero (X × SphereTwo) (Fin n)) z = 0 := by
  have h : (ProjectionFamily.zero (X × SphereTwo) (Fin n)) =
      (ProjectionFamily.zero X (Fin n)).pullback (first X) := by
    apply ProjectionFamily.ext
    intro p
    rfl
  rw [h]
  exact firstPullback_canonicalIndex_zero (ProjectionFamily.zero X (Fin n)) z


end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

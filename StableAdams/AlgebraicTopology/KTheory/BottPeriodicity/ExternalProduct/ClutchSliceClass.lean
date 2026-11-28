module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ComplementStabilization
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SplittingMap
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SliceHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The actual normalized clutch slice has the north-pole K₀ class. -/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}

/-- On every finite product-sphere projection, the north restriction used by
the Bott splitting is exactly the normalized clutch's equator slice. -/
theorem northSlice_projection_toKZero_eq_clutchSlice
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    KZeroSpace.map (northSlice X) Q.toKZero =
      (parametricClutchSlice Q z).toKZero := by
  rw [KZeroSpace.map_northSlice_eq_equatorSlice X z]
  change KZeroSpace.map (parametricEquatorSlice X z) Q.toKZero =
    (Q.pullback (parametricEquatorSlice X z)).toKZero
  exact (ProjectionFamily.toKZero_pullback (parametricEquatorSlice X z) Q).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

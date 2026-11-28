module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SplittingMap
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.HemisphereFrames
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.Topology.Sphere.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The north-pole and equator parameter slices agree on K₀

The forward Bott splitting reads its first coordinate at the literal north
pole, while normalized clutch frames use an equator anchor. Path connectedness
of the actual Euclidean two-sphere makes these pullback maps equal in finite
projection-cycle K₀, even for an empty compact parameter space.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- The two parameter slices are homotopic through the actual Euclidean
sphere. The construction does not need a point of the parameter space. -/
theorem northSlice_homotopic_equatorSlice
    (X : Type*) [TopologicalSpace X] (z : Equator) :
    (northSlice X).Homotopic (parametricEquatorSlice X z) := by
  obtain ⟨p⟩ := PathConnectedSpace.joined bottNorth z.1
  have hconst : (ContinuousMap.const X bottNorth).Homotopic
      (ContinuousMap.const X z.1) := ⟨p.toHomotopyConst⟩
  change ((ContinuousMap.id X).prodMk (ContinuousMap.const X bottNorth)).Homotopic
    ((ContinuousMap.id X).prodMk (ContinuousMap.const X z.1))
  exact (ContinuousMap.Homotopic.refl (ContinuousMap.id X)).prodMk hconst

/-- The first-coordinate K₀ restriction is independent of whether it uses
the north pole or a chosen equator point. -/
theorem KZeroSpace.map_northSlice_eq_equatorSlice
    (X : Type*) [TopologicalSpace X] [CompactSpace X] (z : Equator) :
    KZeroSpace.map (northSlice X) =
      KZeroSpace.map (parametricEquatorSlice X z) :=
  KZeroSpace.map_homotopic (northSlice_homotopic_equatorSlice X z)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

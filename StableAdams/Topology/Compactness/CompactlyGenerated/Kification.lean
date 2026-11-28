module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

noncomputable section
universe u v w

open TopologicalSpace
open scoped Topology

namespace StableAdams.MatrixPolarDecomposition.TopologyFrontier

theorem kification_test_lift (K : Type w) (Y : Type v) [tK : TopologicalSpace K]
    [TopologicalSpace Y] [CompactSpace K] [T2Space K] (f : K → Y) (hf : Continuous f) :
    Continuous[tK, compactlyGenerated.{w} Y] f :=
  (@continuous_sigma_iff Y ((S : CompHaus.{w}) × C(S, Y)) (fun p ↦ p.fst) _
    (compactlyGenerated.{w} Y) (fun ⟨⟨_, g⟩, k⟩ ↦ g k)).mp continuous_coinduced_rng
    ⟨CompHaus.of K, ⟨f, hf⟩⟩

theorem kification_counit (Y : Type v) [tY : TopologicalSpace Y] :
    Continuous[compactlyGenerated.{w} Y, tY] (id : Y → Y) :=
  continuous_from_compactlyGenerated id fun _ g ↦ g.continuous

theorem kification_mapping_iff (X : Type u) (Y : Type v) [tX : TopologicalSpace X]
    [TopologicalSpace Y] [UCompactlyGeneratedSpace.{w} X] (f : X → Y) :
    Continuous f ↔ Continuous[tX, compactlyGenerated.{w} Y] f := by
  constructor
  · intro hf
    exact @continuous_from_uCompactlyGeneratedSpace X Y tX (compactlyGenerated.{w} Y) _ f
      fun S g ↦ kification_test_lift S Y (f ∘ g) (hf.comp g.continuous)
  · intro hf
    exact @Continuous.comp X Y Y tX (compactlyGenerated.{w} Y) _ (g := id) (f := f)
      (kification_counit Y) hf

theorem kification_generated (Y : Type v) [tY : TopologicalSpace Y] :
    @UCompactlyGeneratedSpace.{w} Y (compactlyGenerated.{w} Y) := by
  refine @uCompactlyGeneratedSpace_of_continuous_maps Y (compactlyGenerated.{w} Y) ?_
  intro Z tZ f hf
  refine continuous_from_compactlyGenerated f fun S g ↦ ?_
  exact hf S (@ContinuousMap.mk S Y _ (compactlyGenerated.{w} Y) g
    (kification_test_lift S Y g g.continuous))

theorem kification_map_continuous {Y Z : Type v} [TopologicalSpace Y] [TopologicalSpace Z]
    (b : C(Y, Z)) : Continuous[compactlyGenerated.{w} Y, compactlyGenerated.{w} Z] b :=
  continuous_from_compactlyGenerated (t := compactlyGenerated.{w} Z) _ fun S g ↦
    kification_test_lift S Z (b ∘ g) (b.continuous.comp g.continuous)

/-- The kification functor on morphisms. -/
def kificationMap {Y Z : Type v} [TopologicalSpace Y] [TopologicalSpace Z] (b : C(Y, Z)) :
    @ContinuousMap Y Z (compactlyGenerated.{w} Y) (compactlyGenerated.{w} Z) :=
  @ContinuousMap.mk Y Z (compactlyGenerated.{w} Y) (compactlyGenerated.{w} Z) b
    (kification_map_continuous b)

end StableAdams.MatrixPolarDecomposition.TopologyFrontier

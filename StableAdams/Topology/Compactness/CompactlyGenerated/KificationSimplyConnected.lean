module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.MappingSpace.PathComponents
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

open Topology unitInterval
open StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.KifiedSimplyConnected

variable {X : Type u} [TopologicalSpace X]

def path {x y : X} (p : Path x y) : Path (show KSpace X from x) (show KSpace X from y) where
  toFun := p
  continuous_toFun := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, u, u} I X p).1 p.continuous
  source' := p.source
  target' := p.target

theorem pathConnected [PathConnectedSpace X] : PathConnectedSpace (KSpace X) where
  nonempty := ‹PathConnectedSpace X›.nonempty
  joined x y := ⟨path (X := X) (PathConnectedSpace.somePath (show X from x) (show X from y))⟩

theorem simplyConnected [SimplyConnectedSpace X] : SimplyConnectedSpace (KSpace X) := by
  have := pathConnected (X := X)
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map (continuous_ofKSpace X)) (q.map (continuous_ofKSpace X))
  refine ⟨{
    toFun := H
    continuous_toFun := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, u, u}
      (I × I) X H).1 H.continuous
    map_zero_left := H.map_zero_left
    map_one_left := H.map_one_left
    prop' := H.prop
  }⟩

end StableAdams.ArithmeticFractureSquare.KifiedSimplyConnected

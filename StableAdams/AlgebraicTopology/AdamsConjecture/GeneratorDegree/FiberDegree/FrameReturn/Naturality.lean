module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

universe u
noncomputable section

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private markedPoint transportEdge from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
open private edgeIn in descend_frame_path_edge

theorem f4_realized_return_map {S T : SSet.{u}}
    (diagram : pathEdgeShape ⟶ S) (forward : S ⟶ T) (time : unitInterval) :
    SSet.toTop.map forward (f4_realized_return diagram time) =
      f4_realized_return (diagram ≫ forward) time := by
  change SSet.toTop.map forward (SSet.toTop.map diagram (f4_return_shape_path time)) =
    SSet.toTop.map (diagram ≫ forward) (f4_return_shape_path time)
  rw [Functor.map_comp]
  rfl

def f4_twisted_return {T : SSet.{u}} (diagram : pathEdgeShape ⟶ T) (adams : T ⟶ T)
    (mark : T _⦋0⦌)
    (start : SSet.yonedaEquiv ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ diagram) =
      adams.app (op ⦋0⦌) mark)
    (finish : SSet.yonedaEquiv ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ diagram) = mark) :
    Path (SSet.toTop.map adams (vertex mark)) (vertex mark) :=
  (f4_realized_return diagram).cast
    ((congrArg vertex start).trans (vertex_naturality adams mark)).symm (congrArg vertex finish).symm

end StableAdams.RankOneFiberDegree.CoconeGluing

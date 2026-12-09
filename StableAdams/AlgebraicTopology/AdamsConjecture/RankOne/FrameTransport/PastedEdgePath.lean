module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.EdgePath

@[expose] public section

open CategoryTheory CategoryTheory.Limits Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private L transportIn correctionIn edgeIn in descend_frame_path_edge
open private endpoint in transportIn

private def markedPoint {T : SSet.{u}} (e : (Δ[0] : SSet.{u}) ⟶ T) :
    SSet.toTop.obj T := vertex (SSet.yonedaEquiv e)

private def directedPath {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) :
    Path (markedPoint (SSet.stdSimplex.δ 1 ≫ e))
      (markedPoint (SSet.stdSimplex.δ 0 ≫ e)) := by
  refine (f4_directed_simplex_path (SSet.yonedaEquiv e)).cast ?_ ?_
  all_goals simp only [markedPoint, SSet.stdSimplex.yonedaEquiv_δ_comp]

private def intervalChart : (Δ[1] : SSet.{u}) ⟶ L :=
  SSet.stdSimplex.toSSetObjI

private theorem chart_start : SSet.stdSimplex.δ 1 ≫ intervalChart.{u} = endpoint 0 :=
  SSet.stdSimplex.δ_one_toSSetObjI

private theorem chart_end : SSet.stdSimplex.δ 0 ≫ intervalChart.{u} = endpoint 1 :=
  SSet.stdSimplex.δ_zero_toSSetObjI

private abbrev transportEdge : (Δ[1] : SSet.{u}) ⟶ pathEdgeShape :=
  intervalChart ≫ transportIn

private abbrev correctionEdge : (Δ[1] : SSet.{u}) ⟶ pathEdgeShape :=
  intervalChart ≫ correctionIn

private theorem f4_first_join :
    SSet.stdSimplex.δ 0 ≫ transportEdge.{u} = SSet.stdSimplex.δ 1 ≫ correctionEdge.{u} := by
  rw [transportEdge, correctionEdge,
    ← Category.assoc (SSet.stdSimplex.δ 0) intervalChart transportIn,
    ← Category.assoc (SSet.stdSimplex.δ 1) intervalChart correctionIn, chart_end, chart_start]
  simp only [transportIn, correctionIn, ← Category.assoc, pushout.condition]

private theorem f4_second_join :
    SSet.stdSimplex.δ 0 ≫ correctionEdge.{u} = SSet.stdSimplex.δ 1 ≫ edgeIn := by
  rw [correctionEdge, ← Category.assoc, chart_end]
  rw [correctionIn, ← Category.assoc]
  exact pushout.condition

/-- Traverse the original two interval charts followed by the directed attached simplex. -/
def f4_return_shape_path :
    Path (markedPoint (SSet.stdSimplex.δ 1 ≫ transportEdge.{u}))
      (markedPoint (SSet.stdSimplex.δ 0 ≫ edgeIn)) :=
  ((directedPath transportEdge).trans
    ((directedPath correctionEdge).cast (congrArg markedPoint f4_first_join) rfl)).trans
    ((directedPath edgeIn).cast (congrArg markedPoint f4_second_join) rfl)

/-- Realize the pasted return in the recipient of the checked simplicial descent. -/
def f4_realized_return {T : SSet.{u}} (d : pathEdgeShape ⟶ T) :
    Path (markedPoint ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ d))
      (markedPoint ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ d)) := by
  refine (f4_return_shape_path.map (SSet.toTop.map d).hom.continuous).cast ?_ ?_
  all_goals
    unfold markedPoint
    rw [SSet.yonedaEquiv_comp, vertex_naturality]

end StableAdams.RankOneFiberDegree.CoconeGluing

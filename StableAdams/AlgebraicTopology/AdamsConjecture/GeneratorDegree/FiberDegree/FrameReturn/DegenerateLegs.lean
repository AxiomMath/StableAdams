module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

universe u
noncomputable section

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private markedPoint directedPath transportEdge correctionEdge f4_first_join f4_second_join
  from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
open private edgeIn in descend_frame_path_edge

private theorem collapse_two_constant_paths {A : Type u} [TopologicalSpace A] {start middle join finish : A}
    (first : Path start middle) (second : Path middle join) (last : Path join finish)
    (firstConstant : ∀ time, first time = start) (secondConstant : ∀ time, second time = middle) :
    ∃ same : start = join, ((first.trans second).trans last).Homotopic (last.cast same rfl) := by
  have firstEnds : start = middle := (firstConstant 1).symm.trans first.target
  have secondEnds : middle = join := (secondConstant 1).symm.trans second.target
  subst middle
  subst join
  have firstEq : first = Path.refl start := Path.ext (funext firstConstant)
  have secondEq : second = Path.refl start := Path.ext (funext secondConstant)
  refine ⟨rfl, ?_⟩
  rw [firstEq, secondEq, Path.refl_trans_refl, Path.cast_rfl_rfl]
  exact ⟨Path.Homotopy.reflTrans last⟩

private theorem directedPath_map_value {S T : SSet.{u}} (edge : (Δ[1] : SSet.{u}) ⟶ S)
    (cocone : S ⟶ T) (time : unitInterval) :
    SSet.toTop.map cocone (directedPath edge time) = directedPath (edge ≫ cocone) time := by
  change SSet.toTop.map cocone (simplex (SSet.yonedaEquiv edge)
    (stdSimplexHomeomorphUnitInterval.symm time)) = simplex (SSet.yonedaEquiv (edge ≫ cocone))
      (stdSimplexHomeomorphUnitInterval.symm time)
  rw [SSet.yonedaEquiv_comp]
  exact simplex_naturality cocone _ _

private theorem directedPath_constant_of_degenerate {T : SSet.{u}}
    (edge : (Δ[1] : SSet.{u}) ⟶ T) (base : T _⦋0⦌)
    (degenerate : SSet.yonedaEquiv edge = T.σ 0 base) (time : unitInterval) :
    directedPath edge time = vertex base := by
  change simplex (SSet.yonedaEquiv edge) (stdSimplexHomeomorphUnitInterval.symm time) = vertex base
  rw [degenerate]
  change simplex (T.map (SimplexCategory.σ 0).op base) _ = _
  rw [simplex_map]
  exact (TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet _ _).symm

theorem f4_realized_return_homotopic_terminal {T : SSet.{u}} (cocone : pathEdgeShape ⟶ T)
    (transportBase correctionBase : T _⦋0⦌)
    (transportDegenerate : SSet.yonedaEquiv (transportEdge ≫ cocone) = T.σ 0 transportBase)
    (correctionDegenerate : SSet.yonedaEquiv (correctionEdge ≫ cocone) = T.σ 0 correctionBase) :
    ∃ start : markedPoint ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ cocone) =
        markedPoint (SSet.stdSimplex.δ 1 ≫ (edgeIn ≫ cocone)),
      ∃ finish : markedPoint ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ cocone) =
          markedPoint (SSet.stdSimplex.δ 0 ≫ (edgeIn ≫ cocone)),
        (f4_realized_return cocone).Homotopic ((directedPath (edgeIn ≫ cocone)).cast start finish) := by
  let map := SSet.toTop.map cocone
  let first := directedPath transportEdge
  let second := (directedPath correctionEdge).cast (congrArg markedPoint f4_first_join) rfl
  let last := (directedPath edgeIn).cast (congrArg markedPoint f4_second_join) rfl
  have firstConstant : ∀ time, map (first time) = map (first 0) := by
    intro time
    change map (directedPath transportEdge time) = map (directedPath transportEdge 0)
    rw [directedPath_map_value, directedPath_map_value,
      directedPath_constant_of_degenerate _ _ transportDegenerate,
      directedPath_constant_of_degenerate _ _ transportDegenerate]
  have secondConstant : ∀ time, map (second time) = map (second 0) := by
    intro time
    change map (directedPath correctionEdge time) = map (directedPath correctionEdge 0)
    rw [directedPath_map_value, directedPath_map_value,
      directedPath_constant_of_degenerate _ _ correctionDegenerate,
      directedPath_constant_of_degenerate _ _ correctionDegenerate]
  obtain ⟨same, homotopic⟩ := collapse_two_constant_paths
    (first.map map.hom.continuous) (second.map map.hom.continuous) (last.map map.hom.continuous)
    (fun time => (firstConstant time).trans (congrArg map first.source))
    (fun time => (secondConstant time).trans (congrArg map second.source))
  have startMap : markedPoint ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ cocone) =
      map (markedPoint (SSet.stdSimplex.δ 1 ≫ transportEdge)) := by
    unfold markedPoint
    rw [SSet.yonedaEquiv_comp, vertex_naturality]
  have finishMap : markedPoint ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ cocone) =
      map (markedPoint (SSet.stdSimplex.δ 0 ≫ edgeIn)) := by
    unfold markedPoint
    rw [SSet.yonedaEquiv_comp, vertex_naturality]
  have lastStart : map (markedPoint (SSet.stdSimplex.δ 0 ≫ correctionEdge)) =
      markedPoint (SSet.stdSimplex.δ 1 ≫ (edgeIn ≫ cocone)) :=
    (congrArg map (congrArg markedPoint f4_second_join)).trans (by
      unfold markedPoint
      rw [← Category.assoc]
      exact ((congrArg vertex (SSet.yonedaEquiv_comp (SSet.stdSimplex.δ 1 ≫ edgeIn) cocone)).trans
        (vertex_naturality cocone _)).symm)
  have start := startMap.trans (same.trans lastStart)
  have finish := congrArg markedPoint (Category.assoc (SSet.stdSimplex.δ 0) edgeIn cocone)
  refine ⟨start, finish, ?_⟩
  have pasted := homotopic.pathCast startMap finishMap
  rw [← Path.map_trans, ← Path.map_trans] at pasted
  refine pasted.trans ?_
  suffices equal : ((last.map map.hom.continuous).cast same rfl).cast startMap finishMap =
      (directedPath (edgeIn ≫ cocone)).cast start finish by rw [equal]
  apply Path.ext
  funext time
  exact directedPath_map_value edgeIn cocone time

end StableAdams.RankOneFiberDegree.CoconeGluing

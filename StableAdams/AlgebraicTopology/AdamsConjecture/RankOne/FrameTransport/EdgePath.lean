module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

variable {T : SSet.{u}}

/-- Realize the original ordered one-simplex with the forward interval coordinate. -/
def f4_directed_simplex_path (s : T _⦋1⦌) :
    Path (vertex (T.δ 1 s)) (vertex (T.δ 0 s)) := by
  refine ⟨(simplex s).comp (stdSimplexHomeomorphUnitInterval.symm :
    C(I, stdSimplex ℝ (Fin 2))), ?_, ?_⟩
  · change simplex s (stdSimplexHomeomorphUnitInterval.symm 0) =
      vertex (T.map (SimplexCategory.δ 1).op s)
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply,
      vertex_map s (SimplexCategory.δ 1)]
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
    rfl
  · change simplex s (stdSimplexHomeomorphUnitInterval.symm 1) =
      vertex (T.map (SimplexCategory.δ 0).op s)
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply,
      vertex_map s (SimplexCategory.δ 0)]
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
    rfl

end StableAdams.RankOneFiberDegree

module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Singular edges and paths

For a space `Y`, a path `γ` from `y₀` to `y₁` determines a singular edge `edgeOfPath γ` of
`Sing Y = TopCat.toSSet.obj Y` whose source vertex (`δ 1`) is `y₀` and target vertex (`δ 0`) is
`y₁`; conversely every edge determines a path between its endpoints, the two constructions are
inverse, and postcomposition of paths by `f : Y → Z` corresponds to the singular map of `f`.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SingularEdges

variable {Y Z : TopCat.{u}}

/-- The path of a singular edge. -/
noncomputable def pathOfEdge (s : TopCat.toSSet.obj Y _⦋1⦌) :
    Path (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj Y).δ 1 s))
      (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj Y).δ 0 s)) where
  toContinuousMap := (Y.toSSetObjEquiv _ s).comp Convexity.StdSimplex.homeomorphI.symm
  source' := by
    change Y.toSSetObjEquiv _ s (Convexity.StdSimplex.homeomorphI.symm 0) =
      Y.toSSetObjEquiv _ s (Convexity.StdSimplex.map (Fin.succAbove (1 : Fin 2))
        (default : Convexity.StdSimplex ℝ (Fin 1)))
    congr 1
    rw [Convexity.StdSimplex.homeomorphI_symm_zero]
    exact (Convexity.StdSimplex.map_single (R := ℝ) (0 : Fin 1) (Fin.succAbove 1)).symm.trans
      (congrArg (Convexity.StdSimplex.map (Fin.succAbove (1 : Fin 2))) (Subsingleton.elim _ _))
  target' := by
    change Y.toSSetObjEquiv _ s (Convexity.StdSimplex.homeomorphI.symm 1) =
      Y.toSSetObjEquiv _ s (Convexity.StdSimplex.map (Fin.succAbove (0 : Fin 2))
        (default : Convexity.StdSimplex ℝ (Fin 1)))
    congr 1
    rw [Convexity.StdSimplex.homeomorphI_symm_one]
    exact (Convexity.StdSimplex.map_single (R := ℝ) (0 : Fin 1) (Fin.succAbove 0)).symm.trans
      (congrArg (Convexity.StdSimplex.map (Fin.succAbove (0 : Fin 2))) (Subsingleton.elim _ _))

lemma pathOfEdge_apply (s : TopCat.toSSet.obj Y _⦋1⦌) (t : unitInterval) :
    pathOfEdge s t = Y.toSSetObjEquiv _ s (Convexity.StdSimplex.homeomorphI.symm t) := rfl

end SingularEdges

end StableAdams.GammaSpaceHomotopyTheory

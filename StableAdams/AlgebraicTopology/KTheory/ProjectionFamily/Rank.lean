module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Point.Eigenvalue

@[expose] public section

/-!
# Rank of continuous complex projection families

The scalar trace of a finite complex star projection is its rank. A continuous
projection family therefore has continuous natural-valued rank, since the
natural numbers embed topologically in the real numbers. On a preconnected
base this rank is constant.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

namespace ProjectionFamily

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The finite matrix rank of a continuous complex projection family is
continuous as a natural-valued function. -/
theorem continuous_rank (p : ProjectionFamily X (Fin n)) :
    Continuous (fun x => (p x).rank) := by
  have htrace : Continuous (fun x => (p x).trace) := p.continuous.matrix_trace
  have hreal : Continuous (fun x => ((p x).rank : ℝ)) := by
    have hre : Continuous (fun x => ((p x).trace).re) :=
      Complex.continuous_re.comp htrace
    convert hre using 1
    funext x
    have hx := Cycle.scalar_trace_eq_rank
      (⟨n, p x, p.isStarProjection x⟩ : KTheory.Cycle ℂ)
    simpa using (congrArg Complex.re hx).symm
  exact Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    (by simpa only [Function.comp_def] using hreal)

/-- A finite complex projection family has one rank on a preconnected base. -/
theorem rank_eq_of_preconnected [PreconnectedSpace X]
    (p : ProjectionFamily X (Fin n)) (x y : X) :
    (p x).rank = (p y).rank :=
  PreconnectedSpace.constant ‹PreconnectedSpace X› p.continuous_rank

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory

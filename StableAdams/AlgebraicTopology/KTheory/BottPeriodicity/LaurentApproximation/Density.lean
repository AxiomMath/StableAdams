module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.MatrixCoefficients
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.ContinuousMap.Units
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Convex unit neighborhoods and finite Laurent density

Every pointwise invertible continuous matrix loop lies in an open convex
neighborhood consisting of units. Every open neighborhood of a continuous
matrix loop contains the evaluation of a finite Laurent matrix polynomial.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentOpenNeighborhoodMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- An invertible matrix loop has an open convex neighborhood consisting
entirely of invertible continuous matrix loops. -/
theorem exists_matrixLoop_convex_unit_neighborhood
    [T35Space X] [CompactSpace X]
    (F : C(X × Circle, Matrix ι ι ℂ))
    (hF : ∀ p, IsUnit (F p)) :
    ∃ U : Set C(X × Circle, Matrix ι ι ℂ),
      IsOpen U ∧ Convex ℝ U ∧ F ∈ U ∧ ∀ G ∈ U, IsUnit G := by
  have hunit : IsUnit F := (ContinuousMap.isUnit_iff_forall_isUnit F).2 hF
  have hopen : IsOpen {G : C(X × Circle, Matrix ι ι ℂ) | IsUnit G} := Units.isOpen
  obtain ⟨η, hη, hball⟩ := (Metric.isOpen_iff.mp hopen) F hunit
  refine ⟨Metric.ball F η, Metric.isOpen_ball, convex_ball F η,
    Metric.mem_ball_self hη, ?_⟩
  intro G hG
  exact hball hG

/-- Every open neighborhood of a matrix loop contains an actual finite
Laurent matrix polynomial evaluation. -/
theorem exists_matrixLaurentEval_mem_open
    [T35Space X] [CompactSpace X]
    (F : C(X × Circle, Matrix ι ι ℂ))
    (U : Set C(X × Circle, Matrix ι ι ℂ))
    (hU : IsOpen U) (hFU : F ∈ U) :
    ∃ a : ℤ →₀ C(X, Matrix ι ι ℂ), matrixLaurentEval X a ∈ U := by
  obtain ⟨η, hη, hball⟩ := (Metric.isOpen_iff.mp hU) F hFU
  obtain ⟨a, ha⟩ := exists_matrix_laurent_polynomial_approximation X F η hη
  refine ⟨a, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact ha

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

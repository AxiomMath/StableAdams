module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentIndex
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.ContinuousMap.Units
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent of the finite Laurent spectral class to invertible matrix loops

An open convex unit neighborhood contains finite Laurent approximants.
Their corrected genuine spectral K₀ classes agree because any two members
of that neighborhood have an invertible straight-line interpolation.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentIndexDescentMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- A Laurent polynomial whose loop lies in a set of units has an
invertible circle boundary. -/
theorem matrixLaurentEval_unit_of_mem
    (U : Set C(X × Circle, Matrix ι ι ℂ))
    (hU : ∀ G ∈ U, IsUnit G)
    (a : ℤ →₀ C(X, Matrix ι ι ℂ))
    (ha : matrixLaurentEval X a ∈ U) :
    ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p) :=
  (ContinuousMap.isUnit_iff_forall_isUnit _).mp (hU _ ha)

variable [CompactSpace X]

/-- Two finite Laurent approximants in one convex unit neighborhood
have the same corrected genuine spectral K₀ class. -/
theorem matrixLaurentSpectralIndex_eq_of_mem_convex_unit
    (U : Set C(X × Circle, Matrix ι ι ℂ))
    (hconv : Convex ℝ U)
    (hU : ∀ G ∈ U, IsUnit G)
    (a b : ℤ →₀ C(X, Matrix ι ι ℂ))
    (ha : matrixLaurentEval X a ∈ U)
    (hb : matrixLaurentEval X b ∈ U) :
    matrixLaurentSpectralIndex X a (matrixLaurentEval_unit_of_mem X U hU a ha) =
      matrixLaurentSpectralIndex X b (matrixLaurentEval_unit_of_mem X U hU b hb) := by
  apply matrixLaurentSpectralIndex_linearHomotopy X a b
    (matrixLaurentEval_unit_of_mem X U hU a ha)
    (matrixLaurentEval_unit_of_mem X U hU b hb)
  intro p
  have hend : matrixLaurentEval X a +
      (matrixLaurentEval X b - matrixLaurentEval X a) ∈ U := by
    simpa only [show matrixLaurentEval X a +
      (matrixLaurentEval X b - matrixLaurentEval X a) =
      matrixLaurentEval X b by abel] using hb
  have hpath : IsUnit (matrixLaurentEval X a +
      (p.1.2 : ℝ) • (matrixLaurentEval X b - matrixLaurentEval X a)) :=
    hU _ (hconv.add_smul_mem ha hend p.1.2.property)
  exact (ContinuousMap.isUnit_iff_forall_isUnit _).mp hpath (p.1.1, p.2)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

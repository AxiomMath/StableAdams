module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentIndexConvexNeighborhood
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.Density
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Computation and finite representatives of the loop spectral index

The representative-independent index agrees with the corrected finite
spectral class on an exact Laurent loop. Every invertible continuous loop has
an actual Laurent representative joined to it by an invertible straight line,
and that representative computes its index.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance laurentLoopIndexPropertiesMatrixTopology :
    TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

variable [T35Space X] [CompactSpace X]

/-- On a loop that is already a finite Laurent evaluation, the loop index is
exactly its corrected genuine finite spectral class. -/
theorem matrixLoopSpectralIndex_laurentEval
    (a : ℤ →₀ C(X, Matrix ι ι ℂ))
    (ha : ∀ p, IsUnit (matrixLaurentEval X a p)) :
    matrixLoopSpectralIndex X (matrixLaurentEval X a) ha =
      matrixLaurentSpectralIndex X a ha := by
  obtain ⟨U, hUopen, hUconv, hFU, hUunit⟩ :=
    exists_matrixLoop_convex_unit_neighborhood X (matrixLaurentEval X a) ha
  let P : MatrixLaurentIndexPresentation X (matrixLaurentEval X a) := {
    U := U
    openU := hUopen
    convexU := hUconv
    F_mem := hFU
    unitU := hUunit
    a := a
    a_mem := hFU
  }
  simpa only [MatrixLaurentIndexPresentation.value] using
    matrixLoopSpectralIndex_eq_presentation X (matrixLaurentEval X a) ha P

/-- Every invertible matrix loop has an invertible finite Laurent
representative connected to the original loop by a pointwise invertible
straight line. Its corrected spectral class computes the loop index. -/
theorem exists_laurent_homotopy_computing_matrixLoopSpectralIndex
    (F : C(X × Circle, Matrix ι ι ℂ))
    (hF : ∀ p, IsUnit (F p)) :
    ∃ a : ℤ →₀ C(X, Matrix ι ι ℂ),
      ∃ ha : ∀ p, IsUnit (matrixLaurentEval X a p),
        (∀ t : ℝ, t ∈ Set.Icc 0 1 →
          IsUnit (F + t • (matrixLaurentEval X a - F))) ∧
        matrixLoopSpectralIndex X F hF = matrixLaurentSpectralIndex X a ha := by
  obtain ⟨P⟩ := exists_matrixLaurentIndexPresentation X F hF
  let ha := matrixLaurentEval_unit_of_mem X P.U P.unitU P.a P.a_mem
  refine ⟨P.a, ha, ?_, ?_⟩
  · intro t ht
    have hend : F + (matrixLaurentEval X P.a - F) ∈ P.U := by
      simpa only [show F + (matrixLaurentEval X P.a - F) =
        matrixLaurentEval X P.a by abel] using P.a_mem
    exact P.unitU _ (P.convexU.add_smul_mem P.F_mem hend ht)
  · exact matrixLoopSpectralIndex_eq_presentation X F hF P

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

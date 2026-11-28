module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilAlignedPath
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Reindex
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Homotopy
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import StableAdams.Analysis.Matrix.PolarDecomposition.BlockSum
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointIdentityBlock
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zero endpoint of the aligned adjointed polynomial clutch

At time zero the aligned stable pencil is the original polynomial, with its
leading finite index renamed, plus a constant identity block.  Polar
normalization preserves this block form.  The finite renaming leaves the
actual adjointed clutch class unchanged, and the identity block contributes
its genuine constant projection-family class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {n : ℕ}

local instance alignedAdjointZeroMatrixTopology :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The original polynomial's polar loop after the fixed leading-block
finite reindexing used by the aligned stable pencil. -/
def matrixPolynomialAlignedHeadPolarLoop
    (b : ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    C(X × CircleOne, UnitaryMatrices (Fintype.card (Fin n))) :=
  polarUnitaryMatrixFamily
    (finiteReindexedMatrixFamily (stabilizedFinHeadEquiv (Fin n))
      (matrixLoopOnCircleOne (matrixPolynomialCircleEval X b)))
    (finiteReindexedMatrixFamily_isUnit (stabilizedFinHeadEquiv (Fin n))
      (matrixLoopOnCircleOne (matrixPolynomialCircleEval X b))
      (matrixLoopOnCircleOne_isUnit (matrixPolynomialCircleEval X b) hb))

omit [LocallyCompactSpace X] [CompactSpace X] in
/-- The time-zero aligned polar loop is literally the reindexed original
polar loop followed by a full identity block. -/
theorem matrixPolynomialStablePencilAlignedPolar_zero_blockFull
    (b : ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : X × CircleOne) :
    (parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
        (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) p).1 =
      blockSum (matrixPolynomialAlignedHeadPolarLoop X b hb p).1
        (1 : Matrix
          (Fin (matrixPolynomialDegreeBound X b * Fintype.card (Fin n)))
          (Fin (matrixPolynomialDegreeBound X b * Fintype.card (Fin n))) ℂ) := by
  change polarUnitary (matrixPolynomialStablePencilAlignedPath X b
      ((p.1, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
    blockSum
      (polarUnitary
        (Matrix.reindex (stabilizedFinHeadEquiv (Fin n))
          (stabilizedFinHeadEquiv (Fin n))
          (matrixPolynomialCircleEval X b
            (p.1, complexCircleToCircleOne.symm p.2)))) 1
  rw [matrixPolynomialStablePencilAlignedPath_zero]
  apply polarUnitary_blockSum_one
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [Matrix.det_reindex_self]
  exact (Matrix.isUnit_iff_isUnit_det _).1
    (hb (p.1, complexCircleToCircleOne.symm p.2))

/-- The exact aligned time-zero adjointed clutch class equals the original
polynomial's adjointed polar clutch class plus the full recurrence-block
family.  The statement retains the original `Fin n` matrix size. -/
theorem matrixPolynomialStablePencilAlignedAdjoint_zero_blockFull_toKZero
    (b : ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
            (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero =
      (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop
          (matrixLoopPolarOnCircleOne (matrixPolynomialCircleEval X b) hb))).toKZero +
        (fullFamily (X × HemisphereStable.SphereTwo) (matrixPolynomialDegreeBound X b * n)).toKZero := by
  have hBlock := parametricLoopSphereProjection_adjoint_blockFull_toKZero
    (matrixPolynomialAlignedHeadPolarLoop X b hb)
    (parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
        (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
    (matrixPolynomialStablePencilAlignedPolar_zero_blockFull X b hb)
  have hReindex := parametricLoopSphereProjection_adjoint_polar_reindex_toKZero
    (matrixLoopOnCircleOne (matrixPolynomialCircleEval X b))
    (matrixLoopOnCircleOne_isUnit (matrixPolynomialCircleEval X b) hb)
    (stabilizedFinHeadEquiv (Fin n))
  change (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (matrixPolynomialAlignedHeadPolarLoop X b hb))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne (matrixPolynomialCircleEval X b) hb))).toKZero
    at hReindex
  rw [hReindex] at hBlock
  have hRank : matrixPolynomialDegreeBound X b * Fintype.card (Fin n) =
      matrixPolynomialDegreeBound X b * n := by rw [Fintype.card_fin]
  have hFull := congrArg
    (fun r => (fullFamily (X × HemisphereStable.SphereTwo) r).toKZero) hRank
  rw [hFull] at hBlock
  exact hBlock

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

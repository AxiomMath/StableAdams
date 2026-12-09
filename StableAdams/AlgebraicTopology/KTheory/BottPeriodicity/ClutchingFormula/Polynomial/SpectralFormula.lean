module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilAtOne
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilHomotopy
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilAtZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Polynomial adjointed clutch equals the companion spectral Bott class

The aligned stable pencil joins the original polar loop plus its identity
recurrence block to the actual companion pencil.  The two endpoint formulas
and additivity of full projection families cancel that recurrence block.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {n : ℕ}

/-- The reduced genuine adjointed polar-clutch class of a circle-invertible
matrix polynomial is the external Bott class of the nonnormal companion
Riesz projection cycle. -/
theorem matrixPolynomialAdjointPolarClutch_reducedKZero
    (b : ℕ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (hp : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne (matrixPolynomialCircleEval X b) hb))).toKZero -
      (fullFamily (X × SphereTwo) n).toKZero =
    bottExternalTransform X (matrixPolynomialBlockPencilSpectralKZero X b hp) := by
  have hZero := matrixPolynomialStablePencilAlignedAdjoint_zero_blockFull_toKZero
    X b hb
  have hPath := matrixPolynomialStablePencilAlignedAdjointPolarClutch_toKZero
    X b hb
  have hOne := matrixPolynomialStablePencilAlignedAdjointPolar_one_reducedKZero_spectral
    X b hb
  have hRank :
      Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × Fin n) =
        n + matrixPolynomialDegreeBound X b * n := by
    simpa only [Fintype.card_fin] using
      (matrixPolynomialCompanionFullRank_eq_aligned X b)
  have hFull :
      (fullFamily (X × SphereTwo)
        (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × Fin n))).toKZero =
      (fullFamily (X × SphereTwo) n).toKZero +
        (fullFamily (X × SphereTwo)
          (matrixPolynomialDegreeBound X b * n)).toKZero := by
    rw [hRank]
    simpa only [fullFamily_blockDirectSum] using
      (ProjectionFamily.toKZero_blockDirectSum
        (fullFamily (X × SphereTwo) n)
        (fullFamily (X × SphereTwo) (matrixPolynomialDegreeBound X b * n)))
  calc
    (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop
          (matrixLoopPolarOnCircleOne (matrixPolynomialCircleEval X b) hb))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      ((parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (matrixLoopPolarOnCircleOne (matrixPolynomialCircleEval X b) hb))).toKZero +
          (fullFamily (X × SphereTwo)
            (matrixPolynomialDegreeBound X b * n)).toKZero) -
        ((fullFamily (X × SphereTwo) n).toKZero +
          (fullFamily (X × SphereTwo)
            (matrixPolynomialDegreeBound X b * n)).toKZero) := by abel
    _ = (parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (parametricUnitaryLoopTimeSlice
              (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
                (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
              (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero -
        (fullFamily (X × SphereTwo)
          (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × Fin n))).toKZero := by
      rw [hZero, hFull]
    _ = (parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (parametricUnitaryLoopTimeSlice
              (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
                (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
              (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero -
        (fullFamily (X × SphereTwo)
          (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × Fin n))).toKZero := by
      rw [hPath]
    _ = bottExternalTransform X (matrixPolynomialBlockPencilSpectralKZero X b hp) := by
      exact hOne

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

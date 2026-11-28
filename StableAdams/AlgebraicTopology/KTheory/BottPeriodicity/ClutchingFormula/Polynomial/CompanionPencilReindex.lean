module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilAlignedPath
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Homotopy
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.PolarNormalization
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reindexed adjointed clutch of the actual polynomial companion pencil

The aligned stable-pencil path changes its finite matrix coordinates from the
canonical `Fin` block index to the polynomial/recurrence block index. At its
one endpoint the path is the literal polynomial companion pencil.  Polar
normalization and the adjointed clutch K₀ class respect this reindexing.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance companionReindexMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

omit [LocallyCompactSpace X] [CompactSpace X] in
/-- At the actual companion-pencil endpoint, the two polar unitary loops
are related by the finite alignment reindexing. -/
theorem matrixPolynomialStablePencilAlignedPolar_one_reindex
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : X × CircleOne) :
    (parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
        (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) p).1 =
      Matrix.reindex (stablePencilAlignedFinEquiv X b)
        (stablePencilAlignedFinEquiv X b)
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilFinPath X b)
            (matrixPolynomialStablePencilFinPath_isUnit X b hb))
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) p).1 := by
  change polarUnitary
      (matrixPolynomialStablePencilAlignedPath X b
        ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
    Matrix.reindex (stablePencilAlignedFinEquiv X b)
      (stablePencilAlignedFinEquiv X b)
      (polarUnitary (matrixPolynomialStablePencilFinPath X b
        ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)))
  rw [matrixPolynomialStablePencilAlignedPath_apply]
  exact polarUnitary_reindex (stablePencilAlignedFinEquiv X b) _

omit [CompactSpace X] in
/-- The genuine adjointed clutch-projection K₀ class of the aligned,
polar-normalized companion pencil equals the canonical finite-index class. -/
theorem matrixPolynomialStablePencilAlignedAdjointPolar_one_toKZero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
            (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilFinPath X b)
            (matrixPolynomialStablePencilFinPath_isUnit X b hb))
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero := by
  apply parametricLoopSphereProjection_adjoint_reindex_toKZero
    (parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (matrixPolynomialStablePencilFinPath X b)
        (matrixPolynomialStablePencilFinPath_isUnit X b hb))
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
    (parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
        (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
    (stablePencilAlignedFinEquiv X b)
  exact matrixPolynomialStablePencilAlignedPolar_one_reindex X b hb

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilAlignedPath
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Homotopy
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.PolarNormalization
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adjointed polynomial stable-pencil clutch homotopy

The normalized hemisphere transition uses the adjoint of its full unitary
matrix. Apply the checked finite stable-pencil homotopy with this orientation.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open scoped Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance stablePencilAlignedAdjointMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

variable [LocallyCompactSpace X] [CompactSpace X]

/-- The aligned polynomial boundary and its companion pencil have equal
actual adjointed polar clutch K₀ classes. -/
theorem matrixPolynomialStablePencilAlignedAdjointPolarClutch_toKZero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
            (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
            (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero :=
  invertibleMatrixLoopSphereProjection_adjoint_toKZero_homotopy
    (matrixPolynomialStablePencilAlignedPath X b)
    (matrixPolynomialStablePencilAlignedPath_isUnit X b hb)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

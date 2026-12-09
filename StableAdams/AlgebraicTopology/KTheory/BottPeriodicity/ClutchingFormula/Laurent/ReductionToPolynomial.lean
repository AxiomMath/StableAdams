module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.ClearingShift
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamilyTrivial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From a cleared polynomial clutch identity to the Laurent spectral index

The finite Laurent correction was defined with the sign `r • full - spectral`.
The actual adjointed polar clutch of the uncleared loop therefore has the
negative external Bott image of that corrected class, once the separate
polynomial spectral-to-clutch identity has been established.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {n : ℕ}

/-- The checked scalar Laurent shift law reduces the spectral-to-clutch
comparison to the cleared ordinary polynomial. The hypothesis is the exact
polynomial comparison still needed from the stable-pencil/Riesz path. -/
theorem matrixLaurentPolarClutch_reducedKZero_eq_negativeBottSpectral_of_cleared
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (r : ℕ) (hr : matrixLaurentShift X a ≤ r)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hcleared :
      (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop
          (matrixLaurentClearedPolarLoop a r hr ha))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      bottExternalTransform X
        (matrixPolynomialBlockPencilSpectralKZero X
          (matrixLaurentPolynomialCoefficientsAtShift X a r)
          (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr ha))) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      - bottExternalTransform X (matrixLaurentSpectralIndex X a ha) := by
  let S := matrixPolynomialBlockPencilSpectralKZero X
    (matrixLaurentPolynomialCoefficientsAtShift X a r)
    (matrixLaurentPolynomialCoefficientsAtShift_blockUnit X a r hr ha)
  have hindex : matrixLaurentSpectralIndex X a ha =
      r • (fullFamily X n).toKZero - S := by
    calc
      matrixLaurentSpectralIndex X a ha =
          matrixLaurentCorrectedSpectralKZero X a r hr ha :=
        (matrixLaurentCorrectedSpectralKZero_eq_native X a r hr ha).symm
      _ = r • (fullFamily X n).toKZero - S := by
        change r • (ProjectionFamily.trivial X
          (Fin (Fintype.card (Fin n)))).toKZero - S =
            r • (fullFamily X n).toKZero - S
        rw [Fintype.card_fin, fullFamily_eq_trivial]
  have hshift := matrixLaurentClearedPolarLoop_reducedKZero a r hr ha
  rw [hcleared] at hshift
  let L : KZeroSpace (X × SphereTwo) :=
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha))).toKZero -
      (fullFamily (X × SphereTwo) n).toKZero
  have hshift' : bottExternalTransform X S =
      r • bottExternalTransform X (fullFamily X n).toKZero + L := by
    exact hshift
  have hmap : bottExternalTransform X (matrixLaurentSpectralIndex X a ha) =
      r • bottExternalTransform X (fullFamily X n).toKZero -
        bottExternalTransform X S := by
    calc
      _ = bottExternalTransform X (r • (fullFamily X n).toKZero - S) :=
        congrArg (bottExternalTransform X) hindex
      _ = _ := by rw [map_sub, map_nsmul]
  have hcancel (u v w : KZeroSpace (X × SphereTwo)) (h : v = u + w) :
      w = -(u - v) := by
    rw [h]
    abel
  exact (hcancel _ _ L hshift').trans
    (congrArg (fun z : KZeroSpace (X × SphereTwo) => -z) hmap).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

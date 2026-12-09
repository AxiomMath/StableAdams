module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.AffineOrthogonalization
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.ProjectionUnitaryLoop
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorLoopK0
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.LinearPencil.CoefficientPathHomotopy
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The adjointed Riesz clutch class is the Bott external product

The actual contour idempotent and its orthogonalization are joined to an
arbitrary circle-invertible normalized coefficient by two continuous paths.
The adjointed clutch class is preserved along both paths. At the orthogonal
endpoint, the loop is exactly `zP+(1-P)`, whose reduced class is the genuine
Bott external transform.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {N : ℕ}

/-- The continuous nonnormal affine deformation from a coefficient to its
contour idempotent preserves its actual adjointed polar clutch K₀ class. -/
theorem parametricPencilRieszAffineAdjointPolarLoop_toKZero
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (normalizedPencilPolarLoop A h))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (normalizedPencilPolarLoop
          (parametricPencilSpectralProjection X A h)
          (parametricPencilSpectralProjection_pencilUnit A h)))).toKZero := by
  let H := parametricPencilRieszAffineCoefficientPath A h
  have hpath : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1) :=
    parametricPencilRieszAffineCoefficientPath_isUnit A h
  have hzero : normalizedPencilCoefficientTimeSlice H
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = A := by
    apply ContinuousMap.ext
    intro x
    exact parametricPencilRieszAffineCoefficientPath_zero A h x
  have hone : normalizedPencilCoefficientTimeSlice H
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
        parametricPencilSpectralProjection X A h := by
    apply ContinuousMap.ext
    intro x
    exact parametricPencilRieszAffineCoefficientPath_one A h x
  simpa only [hzero, hone] using
    (normalizedPencilPolarLoop_adjoint_toKZero_homotopy H hpath)

/-- Orthogonalizing the actual contour idempotent preserves its genuine
adjointed polar clutch projection class. -/
theorem parametricPencilOrthogonalAffineAdjointPolarLoop_toKZero
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (normalizedPencilPolarLoop
          (parametricPencilSpectralProjection X A h)
          (parametricPencilSpectralProjection_pencilUnit A h)))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (normalizedPencilPolarLoop
          (parametricPencilOrthogonalCoefficient A h)
          (parametricPencilOrthogonalCoefficient_pencilUnit A h)))).toKZero := by
  let H := parametricPencilOrthogonalAffineCoefficientPath A h
  have hpath : ∀ p : (X × Set.Icc (0 : ℝ) 1) × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • H p.1) :=
    parametricPencilOrthogonalAffineCoefficientPath_isUnit A h
  have hzero : normalizedPencilCoefficientTimeSlice H
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
        parametricPencilSpectralProjection X A h := by
    apply ContinuousMap.ext
    intro x
    exact parametricPencilOrthogonalAffineCoefficientPath_zero A h x
  have hone : normalizedPencilCoefficientTimeSlice H
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
        parametricPencilOrthogonalCoefficient A h := by
    apply ContinuousMap.ext
    intro x
    exact parametricPencilOrthogonalAffineCoefficientPath_one A h x
  simpa only [hzero, hone] using
    (normalizedPencilPolarLoop_adjoint_toKZero_homotopy H hpath)

/-- The polar clutch of an arbitrary normalized circle-invertible pencil
agrees, after adjointing, with its genuine orthogonal contour projection loop. -/
theorem parametricPencilRieszOrthogonalAdjointPolarLoop_toKZero
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (normalizedPencilPolarLoop A h))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (normalizedPencilPolarLoop
          (parametricPencilOrthogonalCoefficient A h)
          (parametricPencilOrthogonalCoefficient_pencilUnit A h)))).toKZero :=
  (parametricPencilRieszAffineAdjointPolarLoop_toKZero A h).trans
    (parametricPencilOrthogonalAffineAdjointPolarLoop_toKZero A h)

omit [LocallyCompactSpace X] [CompactSpace X] in
/-- The orthogonalized contour coefficient is the same projection family
used to construct the ordinary positive projection loop. -/
theorem orthogonalPolarLoop_eq_positiveProjectionUnitaryLoop
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    normalizedPencilPolarLoop
      (parametricPencilOrthogonalCoefficient A h)
      (parametricPencilOrthogonalCoefficient_pencilUnit A h) =
        positiveProjectionUnitaryLoop
          (parametricPencilOrthogonalizedProjectionFamily X A h) := by
  rfl

/-- The reduced adjointed polar clutch class of any normalized invertible
finite pencil is the Bott external product of its Hermitian Riesz family. -/
theorem parametricPencilRieszAdjointPolarLoop_reducedKZero_orthogonal
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (normalizedPencilPolarLoop A h))).toKZero -
        (fullFamily (X × SphereTwo) N).toKZero =
      bottExternalTransform X
        (parametricPencilOrthogonalizedProjectionFamily X A h).toKZero := by
  rw [parametricPencilRieszOrthogonalAdjointPolarLoop_toKZero A h,
    orthogonalPolarLoop_eq_positiveProjectionUnitaryLoop A h]
  exact positiveProjectionUnitaryLoop_reducedKZero
    (parametricPencilOrthogonalizedProjectionFamily X A h)

/-- The same equality is expressed in terms of the actual canonical finite
spectral projection-cycle K₀ class. -/
theorem parametricPencilRieszAdjointPolarLoop_reducedKZero_spectral
    (A : C(X, Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (normalizedPencilPolarLoop A h))).toKZero -
        (fullFamily (X × SphereTwo) N).toKZero =
      bottExternalTransform X (parametricPencilSpectralKZero X A h) := by
  have hs : parametricPencilSpectralKZero X A h =
      (parametricPencilOrthogonalizedProjectionFamily X A h).toKZero := by
    change (Cofiber.ProjectionFamily.reindex
      (parametricPencilOrthogonalizedProjectionFamily X A h)
      (Fintype.equivFin (Fin N)).symm).toKZero = _
    exact (ProjectionFamily.toKZero_reindex_fin
      (parametricPencilOrthogonalizedProjectionFamily X A h)
      (Fintype.equivFin (Fin N)).symm).symm
  rw [hs]
  exact parametricPencilRieszAdjointPolarLoop_reducedKZero_orthogonal A h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

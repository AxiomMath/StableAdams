module

public import StableAdams.Analysis.Matrix.RieszProjection.Separation.AffineCoefficient
public import Mathlib.Analysis.Complex.Circle
public import StableAdams.Analysis.Matrix.RieszProjection.Idempotence
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Holomorphic
import StableAdams.Analysis.Matrix.RieszProjection.Separation.EigenvectorIntegral
import StableAdams.Analysis.Matrix.RieszProjection.CommuteCoefficient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual nonnormal Riesz projector separates the affine pencil

The generic eigenvector argument is applied to the contour-defined
normalized-pencil spectral projection. This supplies the missing
pointwise invertibility needed to deform the original normalized
coefficient to its Riesz idempotent.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The genuine contour-defined nonnormal spectral projection acts by
one or zero on each ordinary eigenvector according to its half-plane. -/
theorem normalizedPencilSpectralProjection_mulVec_eigenvector
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A))
    (a : ℂ) (v : κ → ℂ)
    (hv : A *ᵥ v = a • v) (hv0 : v ≠ 0) :
    normalizedPencilSpectralProjection A *ᵥ v =
      (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0) • v := by
  have hcont : ContinuousOn
      (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A)
      (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent A z
      (h z hz)).continuousAt.continuousWithinAt
  have hint : CircleIntegrable
      (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A) 0 1 :=
    hcont.circleIntegrable (by norm_num)
  exact normalizedPencil_contour_mulVec_eigenvector A h a v hv hv0 hint

/-- The straight-line path from a nonnormal normalized coefficient to
its actual contour Riesz projector remains invertible on the unit circle. -/
theorem normalizedPencilSpectralProjection_affine_isUnit
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A))
    (t : Set.Icc (0 : ℝ) 1) (z : Circle) :
    IsUnit (1 + ((z : ℂ) - 1) •
      affineRieszCoefficient A (normalizedPencilSpectralProjection A) t.1) := by
  apply affineRieszPencil_isUnit_of_eigenvector_action A
    (normalizedPencilSpectralProjection A)
    (normalizedPencilSpectralProjection_commute_coefficient A h)
    h
    (by
      intro a v hv0 hv
      exact normalizedPencilSpectralProjection_mulVec_eigenvector A h a v hv hv0)
    t.1 t.property.1 t.property.2 (z : ℂ) z.norm_coe

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

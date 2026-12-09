module

public import StableAdams.Analysis.Matrix.RieszProjection.Idempotence
public import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Continuous
public import StableAdams.Analysis.Matrix.Projection.OrthogonalizationFamily
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous finite nonnormal spectral projection family

The Bochner contour integral varies continuously with any topological
parameter. Its pointwise nonnormal Riesz idempotence gives a continuous
Hermitian projection family after finite orthogonalization.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The genuine matrix-valued spectral contour integral as a continuous
function of the parameter. No compactness assumption on `X` is needed. -/
def parametricPencilSpectralProjection
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X, Matrix κ κ ℂ) := by
  let G := angularPencilIntegrand X A h
  have hc : Continuous (fun x : X =>
      ∫ θ in (0 : ℝ)..2 * Real.pi, G (x, θ)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x θ => G (x, θ))
      (a₀ := 0) (b₀ := 2 * Real.pi)
    change Continuous (fun p : X × ℝ => G p)
    exact G.continuous
  have hscalar : Continuous (fun _ : X =>
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹) := continuous_const
  exact ⟨fun x => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∫ θ in (0 : ℝ)..2 * Real.pi, G (x, θ)),
    hscalar.smul hc⟩

/-- The continuous matrix integral is exactly the pointwise normalized
Riesz matrix from the nonnormal idempotence theorem. -/
theorem parametricPencilSpectralProjection_apply
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (x : X) :
    parametricPencilSpectralProjection X A h x =
      normalizedPencilSpectralProjection (A x) := by
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        angularPencilIntegrand X A h (x, θ)) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(0, 1), (1 + (z - 1) • A x)⁻¹ * A x)
  congr 1
  rw [circleIntegral]
  apply intervalIntegral.integral_congr
  intro θ hθ
  change (circleMap 0 1 θ * Complex.I) •
      ((1 + (circleMap 0 1 θ - 1) • A x)⁻¹ * A x) =
    deriv (circleMap 0 1) θ •
      ((1 + (circleMap 0 1 θ - 1) • A x)⁻¹ * A x)
  rw [deriv_circleMap]

/-- Every parameter value is an algebraic idempotent, with no normality
assumption on the input coefficient family. -/
theorem parametricPencilSpectralProjection_idempotent
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (x : X) :
    parametricPencilSpectralProjection X A h x *
      parametricPencilSpectralProjection X A h x =
        parametricPencilSpectralProjection X A h x := by
  rw [parametricPencilSpectralProjection_apply]
  apply normalizedPencilSpectralProjection_idempotent
  intro z hz
  exact h (x, ⟨z, hz⟩)

/-- Orthogonalizing the nonnormal Riesz idempotent gives an actual finite
continuous family of Hermitian projections. -/
def parametricPencilOrthogonalizedProjectionFamily
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionFamily X κ :=
  orthogonalizedProjectionFamily X
    (parametricPencilSpectralProjection X A h)
    (parametricPencilSpectralProjection_idempotent X A h)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

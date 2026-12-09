module

public import StableAdams.Analysis.Matrix.RieszProjection.Idempotence
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.OuterCauchyTransform
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.CommuteCoefficient
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Holomorphic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Commutation of the genuine nonnormal spectral projection

The normalized-pencil resolvent commutes with its coefficient at every
invertible boundary point. Moving fixed matrix multipliers through the
Bochner circle integral proves that the resulting spectral idempotent also
commutes with that coefficient, without a normality assumption.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The genuine nonnormal Riesz spectral projection commutes with the
coefficient of its normalized pencil. -/
theorem normalizedPencilSpectralProjection_commute_coefficient
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A)) :
    A * normalizedPencilSpectralProjection A =
      normalizedPencilSpectralProjection A * A := by
  let F : ℂ → Matrix κ κ ℂ :=
    fun z => (1 + (z - 1) • A)⁻¹ * A
  let J : Matrix κ κ ℂ := ∮ z in C(0, 1), F z
  have hcont : ContinuousOn F (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent A z
      (h z hz)).continuousAt.continuousWithinAt
  have hint : CircleIntegrable F 0 1 :=
    hcont.circleIntegrable (by norm_num)
  have hpoint : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      A * F z = F z * A := by
    intro z hz
    simpa only [one_smul] using
      (normalizedPencil_integrand_commute_coefficient A z 1 (h z hz))
  have hJ : A * J = J * A := by
    calc
      A * J = ∮ z in C(0, 1), A * F z :=
        (circleIntegral_matrix_mul_left F A hint).symm
      _ = ∮ z in C(0, 1), F z * A :=
        circleIntegral.integral_congr (by norm_num) hpoint
      _ = J * A := circleIntegral_matrix_mul_right F A hint
  change A * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • J) =
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • J) * A
  rw [Matrix.mul_smul, Matrix.smul_mul, hJ]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Analysis.Matrix.RieszProjection.Idempotence
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.CircleIntegral
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Holomorphic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riesz contour projection of a diagonal block pencil

The normalized resolvent of an invertible diagonal block pencil splits
pointwise. Entrywise circle integration then splits its genuine nonnormal
Riesz projection.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable {m n : ℕ}

/-- The genuine nonnormal Riesz contour projection of a canonical finite
diagonal sum is the diagonal sum of the two Riesz projections. -/
theorem normalizedPencilSpectralProjection_blockSum
    (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A))
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • B)) :
    normalizedPencilSpectralProjection (blockSum A B) =
      blockSum (normalizedPencilSpectralProjection A)
        (normalizedPencilSpectralProjection B) := by
  let FA : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun z => (1 + (z - 1) • A)⁻¹ * A
  let FB : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun z => (1 + (z - 1) • B)⁻¹ * B
  let FAB : ℂ → Matrix (Fin (m + n)) (Fin (m + n)) ℂ :=
    fun z => (1 + (z - 1) • blockSum A B)⁻¹ * blockSum A B
  have hAB : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • blockSum A B) := by
    intro z hz
    rw [normalizedPencil_blockSum]
    exact (blockSum_isUnit_iff _ _).2 ⟨hA z hz, hB z hz⟩
  have hcontA : ContinuousOn FA (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent A z
      (hA z hz)).continuousAt.continuousWithinAt
  have hcontB : ContinuousOn FB (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent B z
      (hB z hz)).continuousAt.continuousWithinAt
  have hcontAB : ContinuousOn FAB (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact (differentiableAt_normalizedPencil_resolvent (blockSum A B) z
      (hAB z hz)).continuousAt.continuousWithinAt
  have hintA : CircleIntegrable FA 0 1 := hcontA.circleIntegrable (by norm_num)
  have hintB : CircleIntegrable FB 0 1 := hcontB.circleIntegrable (by norm_num)
  have hintAB : CircleIntegrable FAB 0 1 := hcontAB.circleIntegrable (by norm_num)
  have hpoint : Set.EqOn FAB (fun z => blockSum (FA z) (FB z))
      (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    exact normalizedPencil_resolvent_blockSum A B z (hA z hz) (hB z hz)
  have hintDiag : CircleIntegrable (fun z => blockSum (FA z) (FB z)) 0 1 :=
    (circleIntegrable_congr (by simpa only [abs_one] using hpoint)).mp hintAB
  unfold normalizedPencilSpectralProjection
  calc
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C(0, 1), FAB z) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          (∮ z in C(0, 1), blockSum (FA z) (FB z)) := by
            congr 1
            exact circleIntegral.integral_congr (by norm_num) hpoint
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          blockSum (∮ z in C(0, 1), FA z)
            (∮ z in C(0, 1), FB z) := by
              rw [circleIntegral_blockSum FA FB hintA hintB hintDiag]
    _ = blockSum
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C(0, 1), FA z))
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C(0, 1), FB z)) := by
            rw [blockSum_smul]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

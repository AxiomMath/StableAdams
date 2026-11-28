module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.Separation.ScalarSegment
import StableAdams.Analysis.Matrix.RieszProjection.Separation.InvariantKernelEigenvector
import StableAdams.Analysis.Matrix.RieszProjection.Separation.EigenvectorIntegral

@[expose] public section

/-!
# Nonnormal matrix separation from ordinary eigenvectors

The contour projector's action on ordinary eigenvectors is enough to
prove that its straight-line deformation from a normalized coefficient
stays invertible on the unit circle. A hypothetical singular matrix has
an invariant kernel containing an ordinary eigenvector.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The coefficient along the straight-line deformation from `A` to `P`. -/
def affineRieszCoefficient (A P : Matrix κ κ ℂ) (t : ℝ) : Matrix κ κ ℂ :=
  (1 - t : ℝ) • A + (t : ℝ) • P

/-- Commutation with the projector propagates to the affine coefficient. -/
theorem affineRieszCoefficient_commute
    (A P : Matrix κ κ ℂ) (hAP : A * P = P * A) (t : ℝ) :
    A * affineRieszCoefficient A P t =
      affineRieszCoefficient A P t * A := by
  simp [affineRieszCoefficient, Matrix.mul_add, Matrix.add_mul, hAP]

omit [DecidableEq κ] in
/-- The affine coefficient acts on an ordinary eigenvector by the
corresponding affine scalar coefficient. -/
theorem affineRieszCoefficient_mulVec_eigenvector
    (A P : Matrix κ κ ℂ) (a e : ℂ) (v : κ → ℂ)
    (hA : A *ᵥ v = a • v) (hP : P *ᵥ v = e • v) (t : ℝ) :
    affineRieszCoefficient A P t *ᵥ v =
      ((1 - t : ℝ) • a + (t : ℝ) • e) • v := by
  simp [affineRieszCoefficient, Matrix.add_mulVec, Matrix.smul_mulVec,
    hA, hP, add_smul, ← Complex.coe_smul, smul_smul]

/-- If a commuting projector has its correct scalar Riesz action on every
ordinary eigenvector, its affine deformation from the normalized
coefficient keeps an invertible unit-circle boundary, even when `A` is
nonnormal. -/
theorem affineRieszPencil_isUnit_of_eigenvector_action
    (A P : Matrix κ κ ℂ)
    (hAP : A * P = P * A)
    (hA : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A))
    (hP : ∀ (a : ℂ) (v : κ → ℂ), v ≠ 0 → A *ᵥ v = a • v →
      P *ᵥ v = (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0) • v)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnit (1 + (z - 1) • affineRieszCoefficient A P t) := by
  let C : Matrix κ κ ℂ := affineRieszCoefficient A P t
  let B : Matrix κ κ ℂ := 1 + (z - 1) • C
  have hAC : A * C = C * A := affineRieszCoefficient_commute A P hAP t
  have hAB : A * B = B * A := by
    simp [B, Matrix.mul_add, Matrix.add_mul, hAC]
  by_contra hB
  obtain ⟨a, v, hv0, hAv, hBv⟩ :=
    exists_eigenvector_in_commuting_kernel A B hAB hB
  have hPv := hP a v hv0 hAv
  have hscalar : ∀ w : ℂ, ‖w‖ = 1 → 1 + (w - 1) * a ≠ 0 := by
    intro w hw
    have hws : w ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hw
    exact normalizedPencil_scalar_nonzero_of_isUnit A a v hAv hv0 w (hA w hws)
  have hCv : C *ᵥ v =
      ((1 - t : ℝ) • a + (t : ℝ) •
        (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0)) • v :=
    affineRieszCoefficient_mulVec_eigenvector A P a
      (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0) v hAv hPv t
  have hBv' := normalizedPencil_mulVec_eigenvector C
    ((1 - t : ℝ) • a + (t : ℝ) •
      (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0)) v hCv z
  have hscalarNonzero :=
    scalarNormalizedPencil_affine_nonzero a hscalar t ht0 ht1 z hz
  have hsmul :
      (1 + (z - 1) *
        ((1 - t : ℝ) • a + (t : ℝ) •
          (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0))) • v = 0 := by
    simpa only [B] using hBv'.symm.trans hBv
  exact (smul_ne_zero hscalarNonzero hv0) hsmul

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

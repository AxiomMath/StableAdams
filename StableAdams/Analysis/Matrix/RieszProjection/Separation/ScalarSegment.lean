module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Analysis.Matrix.RieszProjection.Separation.ScalarPole

@[expose] public section

set_option backward.privateInPublic true

/-!
# Scalar separation during the affine Riesz deformation

A coefficient and its spectral endpoint (zero or one) lie on the same
side of the dividing line `Re = 1/2`. Their straight segment stays on
that side, so its normalized scalar pencil has no unit-circle zero.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

private theorem realHalf_convex_gt
    {r s t : ℝ} (hr : (1 / 2 : ℝ) < r) (hs : (1 / 2 : ℝ) < s)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2 : ℝ) < (1 - t) * r + t * s := by
  have hleft : 0 ≤ (1 - t) * (r - 1 / 2) :=
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr.le)
  by_cases ht : t = 0
  · subst t
    simpa using hr
  have hright : 0 < t * (s - 1 / 2) :=
    mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (sub_pos.mpr hs)
  nlinarith

private theorem realHalf_convex_lt
    {r s t : ℝ} (hr : r < (1 / 2 : ℝ)) (hs : s < (1 / 2 : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * r + t * s < (1 / 2 : ℝ) := by
  have hleft : 0 ≤ (1 - t) * (1 / 2 - r) :=
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr.le)
  by_cases ht : t = 0
  · subst t
    simpa using hr
  have hright : 0 < t * (1 / 2 - s) :=
    mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (sub_pos.mpr hs)
  nlinarith

/-- The scalar pencil stays nonzero during deformation toward its Riesz
spectral endpoint. -/
theorem scalarNormalizedPencil_affine_nonzero
    (a : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 1 + (z - 1) * a ≠ 0)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    1 + (z - 1) *
      ((1 - t : ℝ) • a + (t : ℝ) • (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0)) ≠ 0 := by
  have hne : a.re ≠ (1 / 2 : ℝ) :=
    scalarNormalizedPencil_boundary_re_ne_half a h
  by_cases hr : (1 / 2 : ℝ) < a.re
  · have hc : (1 / 2 : ℝ) < ((1 - t : ℝ) • a + (t : ℝ) • (1 : ℂ)).re := by
      simpa only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul] using
        (realHalf_convex_gt hr (by norm_num) ht0 ht1)
    simpa only [hr, ↓reduceIte] using
      (scalarNormalizedPencil_nonzero_of_re_ne_half
        ((1 - t : ℝ) • a + (t : ℝ) • (1 : ℂ)) z (ne_of_gt hc) hz)
  · have hl : a.re < (1 / 2 : ℝ) :=
      lt_of_le_of_ne (le_of_not_gt hr) hne
    have hc : ((1 - t : ℝ) • a + (t : ℝ) • (0 : ℂ)).re < (1 / 2 : ℝ) := by
      simpa only [Complex.add_re, Complex.smul_re, Complex.zero_re, smul_eq_mul] using
        (realHalf_convex_lt hl (by norm_num) ht0 ht1)
    simpa only [hr, ↓reduceIte] using
      (scalarNormalizedPencil_nonzero_of_re_ne_half
        ((1 - t : ℝ) • a + (t : ℝ) • (0 : ℂ)) z (ne_of_lt hc) hz)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

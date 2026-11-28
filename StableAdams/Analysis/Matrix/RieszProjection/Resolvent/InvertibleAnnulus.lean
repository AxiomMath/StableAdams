module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.Resolvent.Holomorphic
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# An invertible annulus for the nonnormal normalized pencil

A finite matrix pencil invertible at every point of the unit circle remains
invertible in a uniform annulus. Compactness of the circle gives a metric
thickening; radial normalization relates that thickening to the norm.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem complex_mem_thickening_unitCircle
    {z : ℂ} {δ : ℝ} (hδone : δ < 1)
    (hz : |‖z‖ - 1| < δ) :
    z ∈ Metric.thickening δ (Metric.sphere (0 : ℂ) 1) := by
  have hznorm : 0 < ‖z‖ := by
    have hleft := (abs_lt.mp hz).1
    linarith
  have hznorm_ne : ‖z‖ ≠ 0 := ne_of_gt hznorm
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    simp [hznorm_ne]
  have humem : u ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu
  have hrep : z = (‖z‖ : ℂ) * u := by
    dsimp [u]
    field_simp [hznorm_ne]
  apply Metric.mem_thickening_iff.mpr
  refine ⟨u, humem, ?_⟩
  calc
    dist z u = ‖z - u‖ := dist_eq_norm z u
    _ = ‖((‖z‖ : ℂ) - 1) * u‖ := by
      conv_lhs => rw [hrep]
      ring_nf
    _ = |‖z‖ - 1| := by
      rw [norm_mul, hu, mul_one]
      have heq : (‖z‖ : ℂ) - 1 = ((‖z‖ - 1 : ℝ) : ℂ) := by norm_cast
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    _ < δ := hz

/-- Any finite normalized pencil invertible on the unit circle remains
invertible whenever the contour radius is sufficiently close to one. -/
theorem normalizedPencil_unit_of_norm_sub_one_lt
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ z : ℂ, |‖z‖ - 1| < δ → IsUnit (1 + (z - 1) • A) := by
  let U : Set ℂ := {z | (1 + (z - 1) • A).det ≠ 0}
  have hdet : Continuous (fun z : ℂ => (1 + (z - 1) • A).det) := by
    apply Continuous.matrix_det
    fun_prop
  have hU : IsOpen U := by
    exact isOpen_ne_fun hdet continuous_const
  have hsub : Metric.sphere (0 : ℂ) 1 ⊆ U := by
    intro z hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (h z hz)).ne_zero
  obtain ⟨ε, hε, hεU⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hU hsub
  refine ⟨min (ε / 2) (1 / 2), by positivity, ?_, ?_⟩
  · exact (min_le_right ..).trans_lt (by norm_num)
  · intro z hz
    have h1' : (min (ε / 2) (1 / 2) : ℝ) < 1 :=
      (min_le_right ..).trans_lt (by norm_num)
    have hδleε : (min (ε / 2) (1 / 2) : ℝ) ≤ ε :=
      (min_le_left ..).trans (half_le_self hε.le)
    have hzU : z ∈ U := hεU
      (Metric.thickening_mono hδleε _
        (complex_mem_thickening_unitCircle h1' hz))
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hzU)



/-- The normalized pencil has explicit inner and outer radii around the unit
circle with every intervening pencil invertible. -/
theorem normalizedPencil_exists_invertible_annulus
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A)) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧
      ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R →
        IsUnit (1 + (z - 1) • A) := by
  obtain ⟨δ, hδ, hδone, hδunit⟩ :=
    normalizedPencil_unit_of_norm_sub_one_lt A h
  refine ⟨1 - δ / 2, 1 + δ / 2, by linarith, by linarith,
    by linarith, ?_⟩
  intro z hzr hzR
  apply hδunit z
  apply abs_lt.mpr
  constructor <;> linarith

/-- A holomorphic nonnormal normalized resolvent has equal contour integrals
on two concentric circles throughout any annulus of invertible pencils. -/
theorem normalizedPencil_resolvent_circleIntegral_eq_of_annulus
    (A : Matrix κ κ ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (h : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R →
      IsUnit (1 + (z - 1) • A)) :
    (∮ z in C(0, R), (1 + (z - 1) • A)⁻¹ * A) =
      ∮ z in C(0, r), (1 + (z - 1) • A)⁻¹ * A := by
  have hc : ContinuousOn
      (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A)
      (Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r) := by
    intro z hz
    have hzr : r ≤ ‖z‖ := by
      have hnot : ¬ ‖z‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz.2
      exact le_of_not_gt hnot
    have hzR : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1
    exact (differentiableAt_normalizedPencil_resolvent A z
      (h z hzr hzR)).continuousAt.continuousWithinAt
  have hd : ∀ z ∈
      (Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r) \ (∅ : Set ℂ),
      DifferentiableAt ℂ
        (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A) z := by
    intro z hz
    have hzr : r ≤ ‖z‖ := by
      have hnot : ¬ ‖z‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1.2
      exact le_of_lt (lt_of_not_ge hnot)
    have hzR : ‖z‖ ≤ R := by
      exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz.1.1)
    exact differentiableAt_normalizedPencil_resolvent A z (h z hzr hzR)
  exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR Set.countable_empty hc hd

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

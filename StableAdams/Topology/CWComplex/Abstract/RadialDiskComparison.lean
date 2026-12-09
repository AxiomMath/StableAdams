module

public import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Radial comparison of disk models

Mathlib's categorical cells `𝔻 n`, `∂𝔻 n` are (lifted) unit balls and spheres of
`EuclideanSpace ℝ (Fin n)`, while the classical disk pairs used by the attachment API are the
unit balls and spheres of `Fin n → ℝ` with the sup norm. A linear equivalence `L : E ≃L F` is
radially rescaled to a norm-preserving homeomorphism `x ↦ (‖x‖ / ‖L x‖) • L x`, which identifies
the two models compatibly with the boundary inclusions.
-/

open Topology Metric

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

section Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F)

/-- The radial rescaling `x ↦ (‖x‖ / ‖L x‖) • L x` of a linear equivalence. -/
def radial (x : E) : F := (‖x‖ / ‖L x‖) • L x

theorem norm_radial (x : E) : ‖radial L x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [radial, hx]
  have hL : L x ≠ 0 := by simpa using hx
  have hL' : ‖L x‖ ≠ 0 := norm_ne_zero_iff.2 hL
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hL']

theorem radial_zero : radial L 0 = 0 := by simp [radial]

theorem continuous_radial : Continuous (radial L) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, radial_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radial]
    simpa using (continuous_norm (E := E)).tendsto 0
  · have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hx)
    exact ((continuous_norm.continuousAt.div (continuous_norm.comp L.continuous).continuousAt
      hL).smul L.continuous.continuousAt)

theorem radial_symm_radial (x : E) : radial L.symm (radial L x) = x := by
  by_cases hx : x = 0
  · simp [hx, radial_zero]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hx)
  have h1 : L.symm (radial L x) = (‖x‖ / ‖L x‖) • x := by simp [radial]
  rw [radial, h1, norm_radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    smul_smul]
  have : ‖x‖ / (‖x‖ / ‖L x‖ * ‖x‖) * (‖x‖ / ‖L x‖) = 1 := by field_simp
  rw [this, one_smul]

/-- **The radial homeomorphism** `E ≃ₜ F`, norm preserving. -/
def radialHomeo : E ≃ₜ F where
  toFun := radial L
  invFun := radial L.symm
  left_inv := radial_symm_radial L
  right_inv y := by simpa using radial_symm_radial L.symm y
  continuous_toFun := continuous_radial L
  continuous_invFun := continuous_radial L.symm

@[simp] theorem radialHomeo_apply (x : E) : radialHomeo L x = radial L x := rfl

theorem norm_radialHomeo (x : E) : ‖radialHomeo L x‖ = ‖x‖ := norm_radial L x

end Radial

/-! ### Comparison of the disk models -/

/-- The norm-preserving homeomorphism from the sup-norm model `Fin n → ℝ` to `ℝⁿ`. -/
def supToEuclid (n : ℕ) : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  radialHomeo (EuclideanSpace.equiv (Fin n) ℝ).symm

theorem norm_supToEuclid (n : ℕ) (x : Fin n → ℝ) : ‖supToEuclid n x‖ = ‖x‖ :=
  norm_radialHomeo _ x

/-- The sup-norm unit sphere is homeomorphic to Mathlib's `∂𝔻 n`. -/
def sphereHomeo (n : ℕ) : sphere (0 : Fin n → ℝ) 1 ≃ₜ (TopCat.diskBoundary.{u} n) :=
  ((supToEuclid n).subtype (p := (· ∈ sphere (0 : Fin n → ℝ) 1))
    (q := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (fun x => by simp [norm_supToEuclid])).trans
    Homeomorph.ulift.{u}.symm

/-- The sup-norm closed unit ball is homeomorphic to Mathlib's `𝔻 n`. -/
def diskHomeo (n : ℕ) : closedBall (0 : Fin n → ℝ) 1 ≃ₜ (TopCat.disk.{u} n) :=
  ((supToEuclid n).subtype (p := (· ∈ closedBall (0 : Fin n → ℝ) 1))
    (q := (· ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (fun x => by simp [norm_supToEuclid])).trans
    Homeomorph.ulift.{u}.symm

/-- The two models are compatible with the boundary inclusions. -/
theorem diskHomeo_incl (n : ℕ) (z : sphere (0 : Fin n → ℝ) 1) :
    diskHomeo.{u} n ⟨z.1, sphere_subset_closedBall z.2⟩ =
      TopCat.diskBoundaryInclusion.{u} n (sphereHomeo.{u} n z) := rfl

end StableAdams.ArithmeticFractureSquare.CWCat

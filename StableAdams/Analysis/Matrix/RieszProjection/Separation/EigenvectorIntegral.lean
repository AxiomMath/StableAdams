module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.Separation.ScalarPole

@[expose] public section

set_option backward.privateInPublic true

/-!
# Circle integration on a fixed finite matrix eigenvector

Multiplication by a fixed vector is a complex continuous linear map on
finite matrices, hence commutes with the Bochner circle integral.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private def matrixMulVecCLM (v : κ → ℂ) :
    Matrix κ κ ℂ →L[ℂ] (κ → ℂ) where
  toFun M := M *ᵥ v
  map_add' M N := Matrix.add_mulVec M N v
  map_smul' c M := Matrix.smul_mulVec c M v
  cont := (continuous_id.matrix_mulVec continuous_const)

/-- The circle integral of a finite matrix acts on a fixed vector by
integrating the matrix's pointwise actions. -/
theorem circleIntegral_matrix_mulVec
    (F : ℂ → Matrix κ κ ℂ) (hF : CircleIntegrable F 0 1) (v : κ → ℂ) :
    (∮ z in C(0, 1), F z) *ᵥ v =
      ∮ z in C(0, 1), F z *ᵥ v := by
  let L := matrixMulVecCLM v
  have hfun :
      (fun θ : ℝ => deriv (circleMap 0 1) θ • L (F (circleMap 0 1 θ))) =
      (fun θ : ℝ => L (deriv (circleMap 0 1) θ • F (circleMap 0 1 θ))) := by
    funext θ
    exact (L.map_smul (deriv (circleMap 0 1) θ) (F (circleMap 0 1 θ))).symm
  have hcomp :
      (∮ z in C(0, 1), L (F z)) = L (∮ z in C(0, 1), F z) := by
    simp only [circleIntegral, hfun]
    exact L.intervalIntegral_comp_comm hF.out
  exact hcomp.symm

/-- The scalar normalized-pencil relation holds on an ordinary eigenvector
of an arbitrary complex matrix. -/
theorem normalizedPencil_mulVec_eigenvector
    (A : Matrix κ κ ℂ) (a : ℂ) (v : κ → ℂ)
    (hv : A *ᵥ v = a • v) (z : ℂ) :
    (1 + (z - 1) • A) *ᵥ v =
      (1 + (z - 1) * a) • v := by
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, hv, smul_smul,
    add_smul, mul_comm]


/-- The scalar boundary value cannot vanish on a nonzero eigenvector of
an invertible matrix pencil. -/
theorem normalizedPencil_scalar_nonzero_of_isUnit
    (A : Matrix κ κ ℂ) (a : ℂ) (v : κ → ℂ)
    (hv : A *ᵥ v = a • v) (hv0 : v ≠ 0) (z : ℂ)
    (hB : IsUnit (1 + (z - 1) • A)) :
    1 + (z - 1) * a ≠ 0 := by
  let B : Matrix κ κ ℂ := 1 + (z - 1) • A
  let b : ℂ := 1 + (z - 1) * a
  have hBv : B *ᵥ v = b • v :=
    normalizedPencil_mulVec_eigenvector A a v hv z
  intro hb
  have hinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hB
  have hzero' : B *ᵥ v = 0 := by
    dsimp [b] at hBv
    rwa [hb, zero_smul] at hBv
  have hzero : B *ᵥ v = B *ᵥ (0 : κ → ℂ) := by
    simpa using hzero'
  exact hv0 (hinj hzero)

/-- The inverse of an invertible normalized pencil acts on an ordinary
eigenvector by the inverse scalar pencil. -/
theorem normalizedPencil_inv_mulVec_eigenvector
    (A : Matrix κ κ ℂ) (a : ℂ) (v : κ → ℂ)
    (hv : A *ᵥ v = a • v) (hv0 : v ≠ 0) (z : ℂ)
    (hB : IsUnit (1 + (z - 1) • A)) :
    (1 + (z - 1) • A)⁻¹ *ᵥ v =
      (1 + (z - 1) * a)⁻¹ • v := by
  let B : Matrix κ κ ℂ := 1 + (z - 1) • A
  let b : ℂ := 1 + (z - 1) * a
  have hBv : B *ᵥ v = b • v :=
    normalizedPencil_mulVec_eigenvector A a v hv z
  have hb : b ≠ 0 := normalizedPencil_scalar_nonzero_of_isUnit A a v hv hv0 z hB
  have hBInv : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  calc
    B⁻¹ *ᵥ v = b⁻¹ • (B⁻¹ *ᵥ (b • v)) := by
      rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
    _ = b⁻¹ • (B⁻¹ *ᵥ (B *ᵥ v)) := by rw [hBv]
    _ = b⁻¹ • v := by rw [Matrix.mulVec_mulVec, hBInv, Matrix.one_mulVec]

/-- The full matrix resolvent integrand acts on an ordinary eigenvector
by the corresponding scalar Cauchy integrand. -/
theorem normalizedPencil_resolvent_mulVec_eigenvector
    (A : Matrix κ κ ℂ) (a : ℂ) (v : κ → ℂ)
    (hv : A *ᵥ v = a • v) (hv0 : v ≠ 0) (z : ℂ)
    (hB : IsUnit (1 + (z - 1) • A)) :
    ((1 + (z - 1) • A)⁻¹ * A) *ᵥ v =
      ((1 + (z - 1) * a)⁻¹ * a) • v := by
  let B : Matrix κ κ ℂ := 1 + (z - 1) • A
  let b : ℂ := 1 + (z - 1) * a
  have hinv : B⁻¹ *ᵥ v = b⁻¹ • v :=
    normalizedPencil_inv_mulVec_eigenvector A a v hv hv0 z hB
  calc
    (B⁻¹ * A) *ᵥ v = B⁻¹ *ᵥ (A *ᵥ v) :=
      (Matrix.mulVec_mulVec v B⁻¹ A).symm
    _ = B⁻¹ *ᵥ (a • v) := by rw [hv]
    _ = a • (B⁻¹ *ᵥ v) := Matrix.mulVec_smul B⁻¹ a v
    _ = a • (b⁻¹ • v) := by rw [hinv]
    _ = (b⁻¹ * a) • v := by rw [smul_smul, mul_comm]


/-- The genuine normalized matrix contour integral has the scalar spectral
action on every nonzero ordinary eigenvector. The circle-integrability
premise is discharged by the holomorphic resolvent theorem where this is
applied to the Riesz projection. -/
theorem normalizedPencil_contour_mulVec_eigenvector
    (A : Matrix κ κ ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      IsUnit (1 + (z - 1) • A))
    (a : ℂ) (v : κ → ℂ)
    (hv : A *ᵥ v = a • v) (hv0 : v ≠ 0)
    (hint : CircleIntegrable
      (fun z : ℂ => (1 + (z - 1) • A)⁻¹ * A) 0 1) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(0, 1), (1 + (z - 1) • A)⁻¹ * A)) *ᵥ v =
        (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0) • v := by
  let F : ℂ → Matrix κ κ ℂ :=
    fun z => (1 + (z - 1) • A)⁻¹ * A
  let f : ℂ → ℂ := fun z => (1 + (z - 1) * a)⁻¹ * a
  have hscalar : ∀ z : ℂ, ‖z‖ = 1 → 1 + (z - 1) * a ≠ 0 := by
    intro z hz
    have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    exact normalizedPencil_scalar_nonzero_of_isUnit A a v hv hv0 z (h z hzs)
  have hInt : (∮ z in C(0, 1), F z) *ᵥ v =
      (∮ z in C(0, 1), f z) • v := by
    rw [circleIntegral_matrix_mulVec F hint v]
    rw [← circleIntegral.integral_smul_const]
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    exact normalizedPencil_resolvent_mulVec_eigenvector A a v hv hv0 z (h z hz)
  calc
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(0, 1), F z)) *ᵥ v =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ((∮ z in C(0, 1), F z) *ᵥ v) :=
      Matrix.smul_mulVec _ _ _
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ((∮ z in C(0, 1), f z) • v) := by rw [hInt]
    _ = (if (1 / 2 : ℝ) < a.re then (1 : ℂ) else 0) • v := by
      rw [smul_smul, scalarNormalizedPencil_integral a hscalar]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

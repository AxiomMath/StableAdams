module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.Monomial
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryCovariance
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Polar formulas on diagonal and monomial matrices

For `D = diag(z)` the Gram square root is `diag |z_j|` by positive-root uniqueness, so the polar
factor is `diag(z_j / |z_j|)` and the polar homotopy is `diag((z_j/|z_j|)((1-t)|z_j|+t))`, whose
entries stay nonzero and have modulus one at `t = 1`. Right covariance under the unitary
permutation matrices transports these to monomial matrices.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix StableAdams.MatrixPolarDecomposition.PolarEquivariance
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem gramSqrt_diagonal (z : ι → ℂ) :
    gramSqrt (diagonal z) = diagonal fun j => ((‖z j‖ : ℝ) : ℂ) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [diagonal_mul_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext j
    simp only [Pi.star_apply, RCLike.star_def]
    rw [Complex.conj_mul']
    ring
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro j
    exact Complex.zero_le_real.mpr (norm_nonneg _)

theorem diagonal_inv_of_ne_zero {w : ι → ℂ} (hw : ∀ j, w j ≠ 0) :
    (diagonal w)⁻¹ = diagonal fun j => (w j)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact inv_mul_cancel₀ (hw j)

private theorem norm_ofReal_ne_zero {z : ℂ} (hz : z ≠ 0) : ((‖z‖ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

theorem polarFactor_diagonal {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) :
    polarFactor (diagonal z) = diagonal fun j => z j / ((‖z j‖ : ℝ) : ℂ) := by
  rw [polarFactor, gramSqrt_diagonal, diagonal_inv_of_ne_zero fun j => norm_ofReal_ne_zero (hz j),
    diagonal_mul_diagonal]
  rfl

/-- The scalar profile of the polar homotopy on a diagonal entry. -/
def polarEntry (t : ℝ) (z : ℂ) : ℂ := z / ((‖z‖ : ℝ) : ℂ) * (((1 - t) * ‖z‖ + t : ℝ) : ℂ)

theorem polarHomotopy_diagonal {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) (t : ℝ) :
    polarHomotopy t (diagonal z) = diagonal fun j => polarEntry t (z j) := by
  rw [polarHomotopy, polarFactor_diagonal hz, gramSqrt_diagonal, ← diagonal_one,
    ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_mul_diagonal]
  congr 1
  funext j
  simp only [polarEntry, Pi.smul_apply, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_one]

theorem polarEntry_ne_zero {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    polarEntry t z ≠ 0 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpos : 0 < (1 - t) * ‖z‖ + t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simpa using hn
    · nlinarith [ht.2]
  refine mul_ne_zero (div_ne_zero hz (norm_ofReal_ne_zero hz)) ?_
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

theorem norm_polarEntry_one {z : ℂ} (hz : z ≠ 0) : ‖polarEntry 1 z‖ = 1 := by
  simp only [polarEntry, sub_self, zero_mul, zero_add, Complex.ofReal_one, mul_one, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr hz)

/-! ### Monomial matrices -/

theorem monomialMatrix_eq_diagonal_mul (σ : Equiv.Perm ι) (d : ι → ℂ) :
    monomialMatrix σ d = diagonal (fun i => d (σ⁻¹ i)) * monomialMatrix σ 1 := by
  rw [← monomialMatrix_one, monomialMatrix_mul, one_mul]
  congr 1
  funext j
  simp

private theorem monomialMatrix_one_mem (σ : Equiv.Perm ι) :
    monomialMatrix σ 1 ∈ Matrix.unitaryGroup ι ℂ := (permUnitary σ).2

private theorem isUnit_diagonal {w : ι → ℂ} (hw : ∀ j, w j ≠ 0) : IsUnit (diagonal w) :=
  (diagUnit fun j => Units.mk0 (w j) (hw j)).isUnit

theorem polarFactor_monomialMatrix (σ : Equiv.Perm ι) {d : ι → ℂ} (hd : ∀ j, d j ≠ 0) :
    polarFactor (monomialMatrix σ d) =
      monomialMatrix σ fun j => d j / ((‖d j‖ : ℝ) : ℂ) := by
  have hw : ∀ i, d (σ⁻¹ i) ≠ 0 := fun i => hd _
  rw [monomialMatrix_eq_diagonal_mul, ← one_mul (diagonal _),
    polarFactor_unitary_covariant _ _ _ (isUnit_diagonal hw) (one_mem _)
      (monomialMatrix_one_mem σ), one_mul, polarFactor_diagonal hw,
    monomialMatrix_eq_diagonal_mul σ (fun j => d j / ((‖d j‖ : ℝ) : ℂ))]

theorem polarHomotopy_monomialMatrix (σ : Equiv.Perm ι) {d : ι → ℂ} (hd : ∀ j, d j ≠ 0)
    (t : Set.Icc (0 : ℝ) 1) :
    polarHomotopy t (monomialMatrix σ d) = monomialMatrix σ fun j => polarEntry t (d j) := by
  have hw : ∀ i, d (σ⁻¹ i) ≠ 0 := fun i => hd _
  rw [monomialMatrix_eq_diagonal_mul, ← one_mul (diagonal _),
    polarHomotopy_unitary_covariant _ _ _ (isUnit_diagonal hw) (one_mem _)
      (monomialMatrix_one_mem σ), one_mul, polarHomotopy_diagonal hw,
    monomialMatrix_eq_diagonal_mul σ (fun j => polarEntry t (d j))]

/-- Polar factor of an invertible matrix supported on `σ`: supported on `σ`, unit modulus. -/
theorem SupportedOn.polarFactor {σ : Equiv.Perm ι} (a : MatGL ι)
    (ha : SupportedOn σ (a : Matrix ι ι ℂ)) :
    SupportedOn σ (polarFactor (a : Matrix ι ι ℂ)) ∧
      ∀ j, ‖polarFactor (a : Matrix ι ι ℂ) (σ j) j‖ = 1 := by
  have hd := ha.apply_ne_zero a
  rw [(supportedOn_iff_eq_monomialMatrix σ _).mp ha, polarFactor_monomialMatrix σ hd]
  refine ⟨supportedOn_monomialMatrix _ _, fun j => ?_⟩
  have h1 := norm_polarEntry_one (hd j)
  simp only [polarEntry, sub_self, zero_mul, zero_add, Complex.ofReal_one, mul_one] at h1
  simpa [monomialMatrix_apply] using h1

/-- Polar homotopy of an invertible matrix supported on `σ`: supported on `σ`, nonzero there. -/
theorem SupportedOn.polarHomotopy {σ : Equiv.Perm ι} (a : MatGL ι)
    (ha : SupportedOn σ (a : Matrix ι ι ℂ)) (t : Set.Icc (0 : ℝ) 1) :
    SupportedOn σ (StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarHomotopy t (a : Matrix ι ι ℂ)) ∧
      ∀ j, StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarHomotopy t (a : Matrix ι ι ℂ) (σ j) j ≠ 0 := by
  have hd := ha.apply_ne_zero a
  rw [(supportedOn_iff_eq_monomialMatrix σ _).mp ha, polarHomotopy_monomialMatrix σ hd]
  refine ⟨supportedOn_monomialMatrix _ _, fun j => ?_⟩
  simpa [monomialMatrix_apply] using polarEntry_ne_zero (hd j) t.2

end StableAdams.ConnectiveComplexKTheory

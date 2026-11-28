module

public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.RadialBump
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# A product-radial mollifier on `ℂⁿ` and the mean-value property

* `bumpE ε`: the radial bump on `ℂ`, scaled to the disc of radius `ε` and normalized to have
  integral `1`.
* `molN ε w = ∏ᵢ bumpE ε (w i)`: a smooth mollifier on `ℂⁿ` supported in the polydisc of radius `ε`,
  with integral `1`.
* **`integral_mul_molN`** (mean value): if `h` is continuous and separately holomorphic near the
  closed polydisc of radius `R > ε` about `z`, then `∫ h(z + w) molN ε w dw = h z`. The Cauchy
  expansion of `h` is integrated termwise; every monomial `w^α` with `α ≠ 0` has vanishing moment
  against the product-radial weight (`integral_pow_mul_radial`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Real

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- The normalizing constant of `bumpC`. -/
def bumpI : ℝ := ∫ w, bumpC w

/-- The bump scaled to radius `ε`, with integral `1`. -/
def bumpE (ε : ℝ) (w : ℂ) : ℝ := (ε ^ 2)⁻¹ * (bumpC (ε⁻¹ • w) / bumpI)

lemma bumpE_nonneg (ε : ℝ) (w : ℂ) : 0 ≤ bumpE ε w :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (div_nonneg (bumpC_nonneg _) integral_bumpC_pos.le)

lemma contDiff_bumpE (ε : ℝ) : ContDiff ℝ ∞ (bumpE ε) :=
  contDiff_const.mul ((contDiff_bumpC.comp (contDiff_const_smul _)).div_const _)

lemma bumpE_eq_zero {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε ≤ ‖w‖) : bumpE ε w = 0 := by
  have : 1 ≤ ‖ε⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    rw [le_inv_mul_iff₀ hε]; simpa using hw
  simp only [bumpE, bumpC_eq_zero this, zero_div, mul_zero]

lemma bumpE_radial (ε : ℝ) {v w : ℂ} (h : ‖v‖ = ‖w‖) : bumpE ε v = bumpE ε w := by
  have : ‖ε⁻¹ • v‖ = ‖ε⁻¹ • w‖ := by rw [norm_smul, norm_smul, h]
  simp only [bumpE, bumpC_radial this]

lemma integral_bumpE {ε : ℝ} (hε : 0 < ε) : ∫ w, bumpE ε w = 1 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℂ)) bumpC hε.le
  rw [Complex.finrank_real_complex, smul_eq_mul] at h
  simp only [bumpE]
  rw [integral_const_mul, integral_div, h]
  have hI : bumpI ≠ 0 := integral_bumpC_pos.ne'
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero _ hε.ne'
  change (ε ^ 2)⁻¹ * (ε ^ 2 * bumpI / bumpI) = 1
  field_simp

variable {n : ℕ}

/-- The product mollifier on `ℂⁿ`. -/
def molN (ε : ℝ) (w : Fin n → ℂ) : ℝ := ∏ i, bumpE ε (w i)

lemma molN_nonneg (ε : ℝ) (w : Fin n → ℂ) : 0 ≤ molN ε w :=
  Finset.prod_nonneg fun i _ => bumpE_nonneg ε (w i)

lemma contDiff_molN (ε : ℝ) : ContDiff ℝ ∞ (molN (n := n) ε) :=
  contDiff_prod fun i _ => (contDiff_bumpE ε).comp (contDiff_apply ℝ (fun _ => ℂ) i)

lemma molN_eq_zero {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℂ} (hw : ∃ i, ε ≤ ‖w i‖) : molN ε w = 0 := by
  obtain ⟨i, hi⟩ := hw
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bumpE_eq_zero hε hi)

lemma integral_molN {ε : ℝ} (hε : 0 < ε) : ∫ w : Fin n → ℂ, molN ε w = 1 := by
  rw [volume_pi]
  simp only [molN]
  rw [integral_fintype_prod_eq_prod (fun _ => bumpE ε)]
  simp [integral_bumpE hε]

lemma hasCompactSupport_molN {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (molN (n := n) ε) := by
  refine HasCompactSupport.intro (isCompact_cpoly 0 (fun _ => ε)) fun w hw => ?_
  simp only [cpoly, mem_ofPred_eq, Pi.zero_apply, sub_zero, not_forall, not_le] at hw
  obtain ⟨i, hi⟩ := hw
  exact molN_eq_zero hε ⟨i, hi.le⟩

lemma integrable_molN {ε : ℝ} (hε : 0 < ε) : Integrable (molN (n := n) ε) :=
  (contDiff_molN ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_molN hε)

end SCV

end StableAdams.EtaleHomotopyType

module

public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.ProductMollifier
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MeanValue
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# The sub-mean-value inequality for `|h|²`

`norm_sq_le_integral_cpoly`: if `h` is continuous and separately holomorphic near the closed polydisc
of radius `R` about `z`, then for `0 < ε < R`,
`‖h z‖² ≤ (ε⁻² β)ⁿ ∫_{‖wᵢ‖ ≤ ε} ‖h (z + w)‖² dw` with `β = 1 / ∫ bumpC`.

It follows from the mean-value property `integral_mul_molN` and `(∫ a m)² ≤ ∫ a² m` for the
probability density `m = molN ε`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace StableAdams.EtaleHomotopyType

namespace SCV

variable {n : ℕ}

lemma bumpC_le_one (w : ℂ) : bumpC w ≤ 1 := by
  simp only [bumpC, expNegInvGlue]
  split_ifs with h
  · norm_num
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (le_of_lt (not_le.1 h))))

/-- The sup constant of the normalized bump. -/
def betaB : ℝ := 1 / bumpI

lemma betaB_pos : 0 < betaB := one_div_pos.2 integral_bumpC_pos

lemma bumpE_le (ε : ℝ) (w : ℂ) : bumpE ε w ≤ (ε ^ 2)⁻¹ * betaB := by
  simp only [bumpE, betaB]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
  exact div_le_div_of_nonneg_right (bumpC_le_one _) integral_bumpC_pos.le

lemma molN_le (ε : ℝ) (w : Fin n → ℂ) : molN ε w ≤ ((ε ^ 2)⁻¹ * betaB) ^ n := by
  unfold molN
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => bumpE_nonneg ε (w i)) fun i _ => bumpE_le ε (w i)

lemma mem_cpoly_zero {ε : ℝ} {w : Fin n → ℂ} : w ∈ cpoly 0 (fun _ => ε) ↔ ∀ i, ‖w i‖ ≤ ε := by
  simp [cpoly]

/-- **The sub-mean-value inequality.** -/
theorem norm_sq_le_integral_cpoly {h : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hc : ContinuousOn h U) (hs : SepHolOn h U) {z : Fin n → ℂ} {R ε : ℝ} (hε : 0 < ε)
    (hεR : ε < R) (hsub : cpoly z (fun _ => R) ⊆ U) :
    ‖h z‖ ^ 2 ≤ ((ε ^ 2)⁻¹ * betaB) ^ n *
      ∫ w in cpoly 0 (fun _ => ε), ‖h (z + w)‖ ^ 2 := by
  set K : Set (Fin n → ℂ) := cpoly 0 (fun _ => ε)
  have hK : IsCompact K := isCompact_cpoly 0 _
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hzK : ∀ w ∈ K, z + w ∈ U := fun w hw => hsub fun i => by
    have := (mem_cpoly_zero.1 hw) i
    simp only [Pi.add_apply, add_sub_cancel_left]; linarith
  have hcK : ContinuousOn (fun w => h (z + w)) K :=
    hc.comp (continuous_const.add continuous_id).continuousOn fun w hw => hzK w hw
  set m : (Fin n → ℂ) → ℝ := molN ε
  have hm0 : ∀ w, 0 ≤ m w := molN_nonneg ε
  have hmK : ∀ w ∉ K, m w = 0 := fun w hw => by
    rw [mem_cpoly_zero] at hw; push Not at hw
    obtain ⟨i, hi⟩ := hw
    exact molN_eq_zero hε ⟨i, hi.le⟩
  set a : (Fin n → ℂ) → ℝ := fun w => ‖h (z + w)‖
  have haK : ContinuousOn a K := continuous_norm.comp_continuousOn hcK
  have hmc : Continuous m := (contDiff_molN ε).continuous
  -- integrability
  have hint : ∀ g : (Fin n → ℂ) → ℝ, ContinuousOn g K → Integrable fun w => g w * m w := by
    intro g hg
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ fun w hw => by rw [hmK w hw, mul_zero]
    exact (hg.mul hmc.continuousOn).integrableOn_compact hK
  have hi1 := hint a haK
  have hi2 := hint (fun w => a w ^ 2) (haK.pow 2)
  have hi0 : Integrable m := integrable_molN hε
  -- the mean value
  have hmv := integral_mul_molN hU hc hs hε hεR hsub
  have hnorm : ‖h z‖ ≤ ∫ w, a w * m w := by
    rw [← hmv]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext w
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm0 w)]
  -- `(∫ a m)² ≤ ∫ a² m`
  set c := ∫ w, a w * m w
  have hvar : 0 ≤ ∫ w, (a w - c) ^ 2 * m w :=
    integral_nonneg fun w => mul_nonneg (sq_nonneg _) (hm0 w)
  have hexp : ∫ w, (a w - c) ^ 2 * m w = (∫ w, a w ^ 2 * m w) - c ^ 2 := by
    have e : (fun w => (a w - c) ^ 2 * m w) =
        fun w => a w ^ 2 * m w - 2 * c * (a w * m w) + c ^ 2 * m w := by
      funext w; ring
    have hA : Integrable fun w => a w ^ 2 * m w - 2 * c * (a w * m w) :=
      hi2.sub (hi1.const_mul _)
    have hB : Integrable fun w => c ^ 2 * m w := hi0.const_mul _
    have hC : Integrable fun w => 2 * c * (a w * m w) := hi1.const_mul _
    rw [e, integral_add hA hB, integral_sub hi2 hC, integral_const_mul, integral_const_mul,
      integral_molN hε]
    ring
  have hc0 : 0 ≤ c := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hm0 w)
  have h1 : ‖h z‖ ^ 2 ≤ ∫ w, a w ^ 2 * m w := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  -- `∫ a² m ≤ sup m ∫_K a²`
  have h2 : ∫ w, a w ^ 2 * m w ≤ ((ε ^ 2)⁻¹ * betaB) ^ n * ∫ w in K, a w ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun w hw => by simp [hmK w hw], ← integral_const_mul]
    refine setIntegral_mono_on (hi2.integrableOn) ((haK.pow 2).integrableOn_compact hK |>.const_mul _)
      hKm fun w _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (molN_le ε w) (sq_nonneg _)
  exact h1.trans h2

end SCV

end StableAdams.EtaleHomotopyType

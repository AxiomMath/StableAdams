module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.SubMeanValue
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.LinearCoordinateChange
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# Tools for the separating function

* `ofReal_sq_norm_le_of_dom`: if `v` is holomorphic near `cpoly z₀ R` and
  `|v|² ≤ p_*(|G|²)` a.e. on `cpoly z₀ ε`, then
  `|v z₀|² ≤ (ε⁻² β)ⁿ · sup_{cpoly z₀ ε} e^{w} · ‖G‖²_{L²(X, e^{-w∘q})}`.
* `eLpNorm_sq_wmeasX_le_of_dens`: weighted norms are monotone in the weight on the support.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

set_option maxHeartbeats 1600000 in
include hΩ hq hfin in
/-- **The pointwise bound from domination by a fibre sum.** -/
theorem ofReal_sq_norm_le_of_dom {v : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hv : DifferentiableOn ℂ v U) {z₀ : Fin n → ℂ} {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hsub : cpoly z₀ (fun _ => R) ⊆ U) {G : X → ℂ}
    (hG : AEStronglyMeasurable G (muX hΩ hq hsurj hne))
    (hdom : ∀ᵐ z ∂volume, z ∈ cpoly z₀ (fun _ => ε) →
      ENNReal.ofReal (‖v z‖ ^ 2) ≤ pushF q (fun y => ENNReal.ofReal (‖G y‖ ^ 2)) z)
    {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {S : ℝ}
    (hS : ∀ z ∈ cpoly z₀ (fun _ => ε), Real.exp (w z) ≤ S) :
    ENNReal.ofReal (‖v z₀‖ ^ 2) ≤
      ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n * S) *
        eLpNorm G 2 (wmeasX hΩ hq hsurj hne w) ^ 2 := by
  have hmv := norm_sq_le_integral_cpoly hU hv.continuousOn (sepHolOn_of_differentiableOn hU hv)
    hε hεR hsub
  set K : Set (Fin n → ℂ) := cpoly 0 (fun _ => ε)
  have hK : IsCompact K := isCompact_cpoly 0 _
  have hKz : ∀ u ∈ K, z₀ + u ∈ cpoly z₀ (fun _ => ε) := fun u hu i => by
    simpa using (mem_cpoly_zero.1 hu) i
  have hKU : ∀ u ∈ K, z₀ + u ∈ U := fun u hu => hsub fun i => le_trans ((hKz u hu) i) hεR.le
  have hcK : ContinuousOn (fun u => ‖v (z₀ + u)‖ ^ 2) K :=
    (continuous_norm.comp_continuousOn (hv.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn fun u hu => hKU u hu)).pow 2
  set P : (Fin n → ℂ) → ℝ≥0∞ :=
    pushF q fun y => ENNReal.ofReal (‖G y‖ ^ 2 * Real.exp (-w (q y)))
  -- `|G|² ≤ e^{w} |G|² e^{-w}` fibrewise
  have hPw : ∀ z ∈ cpoly z₀ (fun _ => ε),
      pushF q (fun y => ENNReal.ofReal (‖G y‖ ^ 2)) z ≤ ENNReal.ofReal S * P z := by
    intro z hz
    have e : ∀ y : X, (q y : Fin n → ℂ) = z → ENNReal.ofReal (‖G y‖ ^ 2) =
        ENNReal.ofReal (Real.exp (w z)) * ENNReal.ofReal (‖G y‖ ^ 2 * Real.exp (-w (q y))) := by
      intro y hy
      rw [hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]; simp
    have h1 : pushF q (fun y => ENNReal.ofReal (‖G y‖ ^ 2)) z =
        ENNReal.ofReal (Real.exp (w z)) * P z := by
      simp only [P, pushF]
      rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
        finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy => e y ((finite_fib hfin z).mem_toFinset.1 hy)
    rw [h1]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hS z hz)) _
  have hdom' : ∀ᵐ u ∂volume, u ∈ K → ENNReal.ofReal (‖v (z₀ + u)‖ ^ 2) ≤
      ENNReal.ofReal S * P (z₀ + u) := by
    have hq' : ∀ᵐ u ∂volume, z₀ + u ∈ cpoly z₀ (fun _ => ε) →
        ENNReal.ofReal (‖v (z₀ + u)‖ ^ 2) ≤
          pushF q (fun y => ENNReal.ofReal (‖G y‖ ^ 2)) (z₀ + u) :=
      (measurePreserving_add_left volume z₀).quasiMeasurePreserving.ae hdom
    filter_upwards [hq'] with u hu huK
    exact (hu (hKz u huK)).trans (hPw _ (hKz u huK))
  have hI : ENNReal.ofReal (∫ u in K, ‖v (z₀ + u)‖ ^ 2) ≤
      ENNReal.ofReal S * eLpNorm G 2 (wmeasX hΩ hq hsurj hne w) ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (hcK.integrableOn_compact hK)
      (Eventually.of_forall fun u => sq_nonneg _)]
    calc ∫⁻ u in K, ENNReal.ofReal (‖v (z₀ + u)‖ ^ 2)
        ≤ ∫⁻ u in K, ENNReal.ofReal S * P (z₀ + u) :=
          setLIntegral_mono_ae' hK.isClosed.measurableSet hdom'
      _ ≤ ∫⁻ u, ENNReal.ofReal S * P (z₀ + u) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal S * ∫⁻ u, P (z₀ + u) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal S * ∫⁻ z, P z := by rw [lintegral_add_left_eq_self P z₀]
      _ = _ := by rw [eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw hG]
  have hβ : 0 ≤ ((ε ^ 2)⁻¹ * betaB) ^ n := by have := betaB_pos; positivity
  calc ENNReal.ofReal (‖v z₀‖ ^ 2)
      ≤ ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n * ∫ u in K, ‖v (z₀ + u)‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hmv
    _ = ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n) *
          ENNReal.ofReal (∫ u in K, ‖v (z₀ + u)‖ ^ 2) := ENNReal.ofReal_mul hβ
    _ ≤ ENNReal.ofReal (((ε ^ 2)⁻¹ * betaB) ^ n) *
          (ENNReal.ofReal S * eLpNorm G 2 (wmeasX hΩ hq hsurj hne w) ^ 2) :=
        mul_le_mul_right hI _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hβ]

include hfin in
/-- **Comparison of weighted norms.** -/
lemma eLpNorm_sq_wmeasX_le_of_dens {w₁ w₂ : (Fin n → ℂ) → ℝ} (hw₁ : ContinuousOn w₁ Ω)
    (hw₂ : ContinuousOn w₂ Ω) {F : X → ℂ} (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, F y ≠ 0 → Real.exp (-w₂ (q y)) ≤ c * Real.exp (-w₁ (q y))) :
    eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₂) ^ 2 ≤
      ENNReal.ofReal c * eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₁) ^ 2 := by
  rw [eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw₂ hF, eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw₁ hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : F y = 0
  · simp [hy]
  · rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h y hy
    calc ‖F y‖ ^ 2 * Real.exp (-w₂ (q y)) ≤ ‖F y‖ ^ 2 * (c * Real.exp (-w₁ (q y))) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = c * (‖F y‖ ^ 2 * Real.exp (-w₁ (q y))) := by ring

end RDom

end StableAdams.EtaleHomotopyType

module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Measure
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Sheet
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.L2NormSq
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.FormalAdjointMollification
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate

@[expose] public section

/-!
# Weighted `L²` on a finite covering

* `wmeasX hΩ hq hsurj hne w = μX.withDensity e^{-w∘q}`.
* `eLpNorm_sq_wmeasX`: `‖F‖² = ∫⁻ p_*(|F|² e^{-w∘q})`.
* **`eLpNorm_wmeasX_sheet`**: for `F` vanishing off a sheet, `‖F‖_{L²(X)} = ‖p_* F‖_{L²(Ω)}`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  (hsurj : Surjective q) [MeasurableSpace X] [BorelSpace X] (hne : Ω.Nonempty)

/-- The density `e^{-w∘q}` on `X`. -/
def densX (q : X → Ω) (w : (Fin n → ℂ) → ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-w (q x)))

/-- The weighted measure on `X`. -/
def wmeasX (w : (Fin n → ℂ) → ℝ) : Measure X :=
  (muX hΩ hq hsurj hne).withDensity (densX q w)

include hq in
lemma measurable_densX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) :
    Measurable (densX q w) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    (continuous_comp_q hw hq.continuous).neg).measurable

lemma aestronglyMeasurable_wmeasX {w : (Fin n → ℂ) → ℝ} {E : Type*} [NormedAddCommGroup E]
    {F : X → E} (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne)) :
    AEStronglyMeasurable F (wmeasX hΩ hq hsurj hne w) :=
  hF.mono_ac (withDensity_absolutelyContinuous _ _)

include hfin in
/-- **Weighted norms on `X` as integrals of fibre sums.** -/
lemma eLpNorm_sq_wmeasX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {F : X → ℂ}
    (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne)) :
    eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) ^ 2 =
      ∫⁻ z, pushF q (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * Real.exp (-w (q x)))) z := by
  rw [eLpNorm_two_sq _ _ (aestronglyMeasurable_wmeasX hΩ hq hsurj hne hF), wmeasX,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_densX hq hw).aemeasurable
      (hF.enorm.pow_const 2)]
  rw [lintegral_muX' hΩ hq hfin hsurj hne
    ((measurable_densX hq hw).aemeasurable.mul (hF.enorm.pow_const 2))]
  refine lintegral_congr fun z => ?_
  congr 1; funext x
  simp only [Pi.mul_apply, densX]
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    mul_comm]

include hfin in
/-- **The sheet isometry.** -/
lemma eLpNorm_wmeasX_sheet {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {x : X}
    {W : Set (Fin n → ℂ)}
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    {F : X → ℂ} (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne))
    (hFs : ∀ y ∉ sheet hq x W, F y = 0) :
    eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) = eLpNorm (pushF q F) 2 (wmeas Ω w) := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have hWΩ : W ⊆ Ω := hWs.trans (secDom_subset hq (q x))
  suffices hsq : eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) ^ 2 =
      eLpNorm (pushF q F) 2 (wmeas Ω w) ^ 2 by
    calc eLpNorm F 2 (wmeasX hΩ hq hsurj hne w)
        = (eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) :=
          (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
      _ = (eLpNorm (pushF q F) 2 (wmeas Ω w) ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) := by rw [hsq]
      _ = _ := ENNReal.pow_rpow_inv_natCast two_ne_zero _
  rw [eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw hF,
    eLpNorm_sq_eq_lintegral _ _ (aesm_wmeas (aestronglyMeasurable_pushF hΩ hq hfin hsurj hne hF)),
    lintegral_wmeas hΩ hw]
  rw [← setLIntegral_eq_of_support_subset (s := Ω) (f := fun z => pushF q
    (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * Real.exp (-w (q x)))) z)]
  · refine setLIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
    have hs := pushF_of_sheet hq hfin hWs (F := fun y => ENNReal.ofReal (‖F y‖ ^ 2 *
      Real.exp (-w (q y)))) (fun y hy => by simp [hFs y hy]) z
    have hs' := pushF_of_sheet hq hfin hWs hFs z
    rw [hs, hs']
    by_cases hzW : z ∈ W
    · rw [indicator_of_mem hzW, indicator_of_mem hzW]
      have hq' : ((q (sec hq x z) : Ω) : Fin n → ℂ) = z := q_secB hq (q x) ⟨x, rfl⟩ (hWs hzW)
      rw [hq', ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; ring
    · rw [indicator_of_notMem hzW, indicator_of_notMem hzW]
      simp
  · intro z hz
    by_contra hzΩ
    exact hz (pushF_eq_zero fun y hy => absurd (hy ▸ (q y).2) hzΩ)

end RDom

end StableAdams.EtaleHomotopyType

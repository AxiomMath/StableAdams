module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationL2
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationWeightedL2
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationCompactSupport
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.Wirtinger.Calculus

@[expose] public section

/-!
# Mollifying the weak value of `ϑ₁₂`

* `theta12_formula`: `ϑ₁₂ f = -e^{-ψ} (∑ⱼ ∂ⱼ fⱼ - ∑ⱼ ∂ⱼ(φ-ψ) fⱼ)` at points where the weights and
  `f` are differentiable;
* `Vmoll φ ψ w b = -e^{-ψ} (w - ∑ⱼ ∂ⱼ(φ-ψ) bⱼ)`, the weak value of `ϑ₁₂` for a form `b` with weak
  divergence `w`;
* `tendsto_Vmoll`: for `b` and `w` in `L²` and supported in a compact `L ⊆ Ω`, `Vmoll` of the
  mollified `w` and `b` converges to `Vmoll φ ψ w b` in `L²(e^{-(φ-2ψ)})` as `ε → 0`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

/-- The explicit form of `ϑ₁₂` at points where the weights are differentiable. -/
lemma theta12_formula {φ ψ : (Fin n → ℂ) → ℝ} {f : Fin n → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z)
    (hf : ∀ j, DifferentiableAt ℝ (f j) z) :
    theta12 (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f z =
      -((Real.exp (-ψ z) : ℂ) * (∑ j, dzJ j (f j) z -
        ∑ j, dzJ j (phC fun w => φ w - ψ w) z * f j z)) := by
  have hφ₂ : DifferentiableAt ℝ (fun w => φ w - ψ w) z := hφ.sub hψ
  have hwd : DifferentiableAt ℝ (wt fun w => φ w - ψ w) z :=
    Complex.ofRealCLM.differentiableAt.comp z ((Real.differentiable_exp _).comp z hφ₂.neg)
  have hprod : ∀ j, dzJ j (fun w => wt (fun w => φ w - ψ w) w * f j w) z =
      wt (fun w => φ w - ψ w) z * (dzJ j (f j) z -
        dzJ j (phC fun w => φ w - ψ w) z * f j z) := by
    intro j
    rw [dzJ_mul j hwd (hf j), dzJ_wt' hφ₂ j]
    ring
  simp only [theta12, wtInv, hprod]
  have hexp : (Real.exp (φ z - 2 * ψ z) : ℂ) * wt (fun w => φ w - ψ w) z =
      (Real.exp (-ψ z) : ℂ) := by
    simp only [wt]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [← Finset.mul_sum, ← mul_assoc, hexp, Finset.sum_sub_distrib]

lemma aesm_wmeas {Ω : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → ℝ} {E : Type*} [NormedAddCommGroup E]
    {F : (Fin n → ℂ) → E} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable F (wmeas Ω w) :=
  (hF.mono_measure Measure.restrict_le_self).mono_ac (withDensity_absolutelyContinuous _ _)

section compact

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {φ ψ : (Fin n → ℂ) → ℝ}
  (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
  {L : Set (Fin n → ℂ)} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
  {b : Fin n → (Fin n → ℂ) → ℂ} (hb : ∀ j, MemLp (b j) 2 volume)
  (hbL : ∀ j, ∀ z ∉ L, b j z = 0)
  {w : (Fin n → ℂ) → ℂ} (hw : MemLp w 2 volume) (hwL : ∀ z ∉ L, w z = 0)

/-- The weak value of `ϑ₁₂` on mollified forms. -/
def Vmoll (φ ψ : (Fin n → ℂ) → ℝ) (w : (Fin n → ℂ) → ℂ) (b : Fin n → (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  -((Real.exp (-ψ z) : ℂ) * (w z - ∑ j, dzJ j (phC fun w => φ w - ψ w) z * b j z))

set_option maxHeartbeats 1600000 in
include hΩ hφ hψ hL hLΩ hb hbL hw hwL in
/-- **`ϑ₁₂` of the mollified forms converges to `V` in `L²(e^{-(φ-2ψ)})`.** -/
lemma tendsto_Vmoll {δ : ℝ} (hδ : 0 < δ) (hδΩ : cthickening δ L ⊆ Ω) :
    Tendsto (fun ε => eLpNorm (fun z => Vmoll φ ψ (moll ε w) (fun j => moll ε (b j)) z -
      Vmoll φ ψ w b z) 2 (wmeas Ω fun z => φ z - 2 * ψ z)) (𝓝[>] 0) (𝓝 0) := by
  classical
  set L' := cthickening δ L
  have hL' : IsCompact L' := hL.cthickening
  have hw₁ : ContinuousOn (fun z => φ z - 2 * ψ z) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  -- bounds for the coefficients on `L'`
  obtain ⟨M₁, hM₁⟩ := hL'.exists_bound_of_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg)).mono hδΩ)
  have hcoef : ∀ j, ContinuousOn (fun z => dzJ j (phC fun w => φ w - ψ w) z) Ω := fun j => by
    have h1 : ContDiffOn ℝ ∞ (phC fun w => φ w - ψ w) Ω :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ.sub hψ)
    have h2 : ContinuousOn (fderiv ℝ (phC fun w => φ w - ψ w)) Ω :=
      h1.continuousOn_fderiv_of_isOpen hΩ (by simp)
    exact (dzCLM.continuous.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ ℂ (Fin n → ℂ) ℂ).flip (SCV.incl j) |>.continuous.comp_continuousOn h2))
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, ∀ j, ∀ z ∈ L', ‖dzJ j (phC fun w => φ w - ψ w) z‖ ≤ M₂ := by
    choose M hM using fun j => hL'.exists_bound_of_continuousOn ((hcoef j).mono hδΩ)
    exact ⟨∑ j, |M j|, fun j z hz => ((hM j z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))⟩
  set G : ℝ → (Fin n → ℂ) → ℝ := fun ε z => M₁ * (‖moll ε w z - w z‖ +
    M₂ * ∑ j, ‖moll ε (b j) z - b j z‖)
  have hbound : ∀ ε, 0 < ε → ε ≤ δ → ∀ z, ‖Vmoll φ ψ (moll ε w) (fun j => moll ε (b j)) z -
      Vmoll φ ψ w b z‖ ≤ G ε z := by
    intro ε hε hεδ z
    by_cases hz : z ∈ L'
    · have hdiff : Vmoll φ ψ (moll ε w) (fun j => moll ε (b j)) z - Vmoll φ ψ w b z =
          -((Real.exp (-ψ z) : ℂ) * ((moll ε w z - w z) - ∑ j,
            dzJ j (phC fun w => φ w - ψ w) z * (moll ε (b j) z - b j z))) := by
        simp only [Vmoll, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdiff, norm_neg, norm_mul]
      have hM₁z := hM₁ z hz
      refine mul_le_mul hM₁z ?_ (norm_nonneg _) ((norm_nonneg _).trans hM₁z)
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM₂ j z hz) (norm_nonneg _)
    · have h1 : ∀ F : (Fin n → ℂ) → ℂ, (∀ z ∉ L, F z = 0) → moll ε F z = 0 := fun F hF =>
        moll_eq_zero_of_not_cthickening hF hε fun h => hz ((cthickening_mono hεδ L) h)
      have hzL : z ∉ L := fun h => hz (self_subset_cthickening _ h)
      simp [Vmoll, h1 w hwL, hwL z hzL, h1 _ (hbL _), hbL _ z hzL, G]
  -- the bounding norms tend to `0`
  set μ := wmeas Ω fun z => φ z - 2 * ψ z
  have hTw := tendsto_moll_wmeas hw₁ hL hδ hδΩ hw hwL
  have hTb : ∀ j, Tendsto (fun ε => eLpNorm (fun z => moll ε (b j) z - b j z) 2 μ)
      (𝓝[>] 0) (𝓝 0) := fun j => tendsto_moll_wmeas hw₁ hL hδ hδΩ (hb j) (hbL j)
  have hB : Tendsto (fun ε => ‖M₁‖ₑ * (eLpNorm (fun z => moll ε w z - w z) 2 μ +
      ‖M₂‖ₑ * ∑ j, eLpNorm (fun z => moll ε (b j) z - b j z) 2 μ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε => ∑ j, eLpNorm (fun z => moll ε (b j) z - b j z) 2 μ)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => hTb j
    have h2 := ENNReal.Tendsto.const_mul (a := ‖M₂‖ₑ) h1 (Or.inr enorm_ne_top)
    rw [mul_zero] at h2
    have h3 := hTw.add h2
    rw [add_zero] at h3
    have h4 := ENNReal.Tendsto.const_mul (a := ‖M₁‖ₑ) h3 (Or.inr enorm_ne_top)
    rwa [mul_zero] at h4
  have hloc : ∀ F : (Fin n → ℂ) → ℂ, MemLp F 2 volume → ∀ ε, 0 < ε →
      AEStronglyMeasurable (fun z => moll ε F z - F z) μ := fun F hF ε hε =>
    aesm_wmeas ((continuous_moll (hF.locallyIntegrable (by norm_num)) hε).aestronglyMeasurable.sub
      hF.aestronglyMeasurable)
  have hVm : ∀ (w' : (Fin n → ℂ) → ℂ) (b' : Fin n → (Fin n → ℂ) → ℂ),
      AEStronglyMeasurable w' volume → (∀ j, AEStronglyMeasurable (b' j) volume) →
      AEStronglyMeasurable (Vmoll φ ψ w' b') μ := fun w' b' hw' hb' => by
    refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
    have hm := hΩ.measurableSet
    have hs : AEStronglyMeasurable (fun z => ∑ j, dzJ j (phC fun w => φ w - ψ w) z * b' j z)
        (volume.restrict Ω) := by
      have : (fun z => ∑ j, dzJ j (phC fun w => φ w - ψ w) z * b' j z) =
          ∑ j, fun z => dzJ j (phC fun w => φ w - ψ w) z * b' j z := by
        funext z; simp
      rw [this]
      exact Finset.aestronglyMeasurable_sum _ fun j _ =>
        ((hcoef j).aestronglyMeasurable hm).mul ((hb' j).mono_measure Measure.restrict_le_self)
    exact (((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg)).aestronglyMeasurable hm).mul
        ((hw'.mono_measure Measure.restrict_le_self).sub hs)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  have hmoll : ∀ F : (Fin n → ℂ) → ℂ, MemLp F 2 volume → AEStronglyMeasurable (moll ε F) volume :=
    fun F hF => (continuous_moll (hF.locallyIntegrable (by norm_num)) hε.1).aestronglyMeasurable
  refine (eLpNorm_mono_real ((hVm _ _ (hmoll w hw) fun j => hmoll _ (hb j)).sub
    (hVm _ _ hw.aestronglyMeasurable fun j => (hb j).aestronglyMeasurable))
    (hbound ε hε.1 hε.2)).trans ?_
  set A : (Fin n → ℂ) → ℝ := fun z => ‖moll ε w z - w z‖
  set B : (Fin n → ℂ) → ℝ := fun z => ∑ j, ‖moll ε (b j) z - b j z‖
  have hGe : G ε = M₁ • (A + M₂ • B) := rfl
  have hBeq : B = ∑ j, fun z => ‖moll ε (b j) z - b j z‖ := by
    funext z; simp only [B, Finset.sum_apply]
  have hA : eLpNorm A 2 μ = eLpNorm (fun z => moll ε w z - w z) 2 μ :=
    eLpNorm_norm _ (hloc w hw ε hε.1)
  have hBle : eLpNorm B 2 μ ≤ ∑ j, eLpNorm (fun z => moll ε (b j) z - b j z) 2 μ := by
    rw [hBeq]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    exact le_of_eq (Finset.sum_congr rfl fun j _ => eLpNorm_norm _ (hloc _ (hb j) ε hε.1))
  rw [hGe, eLpNorm_const_smul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [hA, eLpNorm_const_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBle zero_le)

end compact

end L2

end StableAdams.EtaleHomotopyType

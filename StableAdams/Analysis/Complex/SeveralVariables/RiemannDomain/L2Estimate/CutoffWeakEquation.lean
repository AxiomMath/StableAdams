module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.L2NormSq
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.MorreyKohnHormander
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ChartPieceWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Weak equations for cut-off forms on `X`

For `f` with weak `ϑ₁₂ f = v` (against compactly supported smooth functions on `X`), weakly
`∂̄`-closed, and a compactly supported smooth `η`:

* `weak_dbar_cutX`: the weak `∂̄_j(ηf_k) - ∂̄_k(ηf_j)` is `f_k ∂̄_jη - f_j ∂̄_kη`;
* `weak_div_cutX`: the weak divergence of `ηf` is `-(∑ⱼ fⱼ (∂ⱼη + η ∂ⱼ(φ-ψ)) - η e^{ψ} v)`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)

lemma dbarX_conj {G : X → ℂ} (hG : SmoothX hq G) (j : Fin n) (y : X) :
    dbarX hq j (fun y' => conj (G y')) y = conj (dzX hq j G y) :=
  dbarJ_conj (F := lift hq G y) (z := q y) j ((hG y).differentiableAt (by simp))

include hΩ in
/-- `∂ⱼ` of a pullback is the pullback of `∂ⱼ`. -/
lemma dzX_pullback (g : (Fin n → ℂ) → ℂ) (j : Fin n) (y : X) :
    dzX hq j (fun y' => g (q y')) y = dzJ j g (q y) :=
  dzJ_congr j (lift_pullback hΩ hq g y)

include hΩ in
lemma dbarX_pullback (g : (Fin n → ℂ) → ℂ) (j : Fin n) (y : X) :
    dbarX hq j (fun y' => g (q y')) y = SCV.dbarJ j g (q y) :=
  dbarJ_congr j (lift_pullback hΩ hq g y)

section meas

variable [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hq in
lemma muX_ac_wmeasX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) :
    muX hΩ hq hsurj hne ≪ wmeasX hΩ hq hsurj hne w :=
  withDensity_absolutelyContinuous' (measurable_densX hq hw).aemeasurable
    (Eventually.of_forall fun y => by simp [densX, Real.exp_pos])

include hfin in
/-- **Weighted `L²` functions vanishing off a compact set are in `L²(μX)`.** -/
lemma memLp_muX_of_wmeasX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {F : X → ℂ}
    (hF : MemLp F 2 (wmeasX hΩ hq hsurj hne w)) {K : Set X} (hK : IsCompact K)
    (hFK : ∀ y ∉ K, F y = 0) : MemLp F 2 (muX hΩ hq hsurj hne) := by
  have hqc : Continuous fun y : X => (q y : Fin n → ℂ) := continuous_subtype_val.comp hq.continuous
  have hKq : IsCompact ((fun y : X => (q y : Fin n → ℂ)) '' K) := hK.image hqc
  have hKΩ : (fun y : X => (q y : Fin n → ℂ)) '' K ⊆ Ω := by rintro _ ⟨y, -, rfl⟩; exact (q y).2
  obtain ⟨C, hC⟩ := hKq.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp_continuousOn hw).mono hKΩ)
  rw [memLp_iff]
  suffices h2 : eLpNorm F 2 (muX hΩ hq hsurj hne) ^ 2 < ⊤ by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h] at h2; simp at h2
  have hFw : eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) ^ 2 < ⊤ :=
    ENNReal.pow_lt_top hF
  have hFa := hF.aestronglyMeasurable.mono_ac (muX_ac_wmeasX hΩ hq hsurj hne hw)
  rw [eLpNorm_two_sq _ _ hF.aestronglyMeasurable] at hFw
  rw [eLpNorm_two_sq _ _ hFa]
  have hFm := hFa.enorm
  rw [wmeasX, lintegral_withDensity_eq_lintegral_mul₀ (measurable_densX hq hw).aemeasurable
    (hFm.pow_const 2)] at hFw
  calc ∫⁻ y, ‖F y‖ₑ ^ 2 ∂muX hΩ hq hsurj hne
      ≤ ∫⁻ y, ENNReal.ofReal |C| * (densX q w * fun y => ‖F y‖ₑ ^ 2) y ∂muX hΩ hq hsurj hne := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ K
        · have hb := hC _ ⟨y, hy, rfl⟩
          simp only [Pi.mul_apply, densX]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine le_mul_of_one_le_left zero_le ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp (w (q y)) ≤ |C| := by
            have hb' : ‖Real.exp (w (q y))‖ ≤ C := hb
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb'
            exact hb'.trans (le_abs_self _)
          calc (1 : ℝ) = Real.exp (w (q y)) * Real.exp (-w (q y)) := by
                rw [← Real.exp_add]; simp
            _ ≤ |C| * Real.exp (-w (q y)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        · simp [hFK y hy]
    _ = ENNReal.ofReal |C| * ∫⁻ y, (densX q w * fun y => ‖F y‖ₑ ^ 2) y ∂muX hΩ hq hsurj hne :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFw

include hΩ hfin in
lemma integrable_wmeasX_mul_niceX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {F G : X → ℂ}
    (hF : MemLp F 2 (wmeasX hΩ hq hsurj hne w)) (hG : NiceX hq G) :
    Integrable (fun y => F y * G y) (muX hΩ hq hsurj hne) := by
  classical
  have hFi : MemLp ((tsupport G).indicator F) 2 (muX hΩ hq hsurj hne) :=
    memLp_muX_of_wmeasX hΩ hq hfin hsurj hne hw
      (hF.indicator (isClosed_tsupport G).measurableSet.nullMeasurableSet)
      hG.2 fun y hy => indicator_of_notMem hy F
  refine (integrable_mul_niceX hΩ hq hfin hsurj hne hFi hG).congr
    (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport G
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]

end meas

section weak

variable [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)
  {φ ψ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
  {η : X → ℂ} (hη : NiceX hq η)

/-- The cut-off form on `X`. -/
def cutBX (η : X → ℂ) (f : Fin n → X → ℂ) (j : Fin n) (y : X) : ℂ := η y * f j y

/-- The weak `∂̄` of a cut-off weakly closed form on `X`. -/
def cutCX (η : X → ℂ) (f : Fin n → X → ℂ) (j k : Fin n) (y : X) : ℂ :=
  f k y * dbarX hq j η y - f j y * dbarX hq k η y

set_option maxHeartbeats 1600000 in
include hΩ hfin hφ hψ hη in
/-- **The weak `∂̄` of a cut-off form on `X`.** -/
theorem weak_dbar_cutX {f : Fin n → X → ℂ}
    (hf : ∀ j, MemLp (f j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z))
    (hN : ∀ j k U, NiceX hq U →
      ∫ z, pushF q (fun y => f k y * dbarX hq j U y - f j y * dbarX hq k U y) z = 0)
    (j k : Fin n) (u : X → ℂ) (hu : NiceX hq u) :
    ∫ z, pushF q (fun y => cutBX η f k y * dbarX hq j u y - cutBX η f j y * dbarX hq k u y) z =
      -∫ z, pushF q (fun y => cutCX hq η f j k y * u y) z := by
  have hw : ContinuousOn (fun z => φ z - ψ z) Ω := hφ.continuousOn.sub hψ.continuousOn
  have hU : NiceX hq fun y => η y * u y := NiceX.mul_left hq hη.1 hu
  have h := hN j k _ hU
  have hint : ∀ l (G : X → ℂ), NiceX hq G → Integrable (pushF q fun y => f l y * G y) := fun l G hG =>
    integrable_pushF_of_muX hΩ hq hfin hsurj hne
      (integrable_wmeasX_mul_niceX hΩ hq hfin hsurj hne hw (hf l) hG)
  have hpt : ∀ y, f k y * dbarX hq j (fun y => η y * u y) y -
      f j y * dbarX hq k (fun y => η y * u y) y =
      (cutBX η f k y * dbarX hq j u y - cutBX η f j y * dbarX hq k u y) +
        cutCX hq η f j k y * u y := fun y => by
    rw [dbarX_mul hΩ hq hη.1 hu.1 j y, dbarX_mul hΩ hq hη.1 hu.1 k y]
    simp only [cutBX, cutCX]; ring
  have hI1 : Integrable fun z => pushF q (fun y => cutBX η f k y * dbarX hq j u y -
      cutBX η f j y * dbarX hq k u y) z := by
    have := (hint k _ (NiceX.mul_left hq hη.1 (hu.dbarX hΩ hq j))).sub
      (hint j _ (NiceX.mul_left hq hη.1 (hu.dbarX hΩ hq k)))
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [← pushF_sub hfin]
    congr 1; funext y; simp only [cutBX]; ring
  have hI2 : Integrable fun z => pushF q (fun y => cutCX hq η f j k y * u y) z := by
    have := (hint k _ (NiceX.mul_right hq (hη.dbarX hΩ hq j) hu.1)).sub
      (hint j _ (NiceX.mul_right hq (hη.dbarX hΩ hq k) hu.1))
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [← pushF_sub hfin]
    congr 1; funext y; simp only [cutCX]; ring
  have e : (fun z => pushF q (fun y => f k y * dbarX hq j (fun y => η y * u y) y -
      f j y * dbarX hq k (fun y => η y * u y) y) z) =
      fun z => pushF q (fun y => cutBX η f k y * dbarX hq j u y -
        cutBX η f j y * dbarX hq k u y) z + pushF q (fun y => cutCX hq η f j k y * u y) z := by
    funext z
    rw [← pushF_add hfin]
    congr 1; funext y
    exact hpt y
  rw [e, integral_add hI1 hI2] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The coefficient `∂ⱼη + η ∂ⱼ(φ-ψ)` on `X`. -/
def cutCoefX (φ ψ : (Fin n → ℂ) → ℝ) (η : X → ℂ) (j : Fin n) (y : X) : ℂ :=
  dzX hq j η y + η y * dzJ j (phC fun w => φ w - ψ w) (q y)

/-- The weak divergence (up to sign) of the cut-off form on `X`. -/
def cutWX (φ ψ : (Fin n → ℂ) → ℝ) (η : X → ℂ) (f : Fin n → X → ℂ) (v : X → ℂ) (y : X) : ℂ :=
  ∑ j, f j y * cutCoefX hq φ ψ η j y - η y * (Real.exp (ψ (q y)) : ℂ) * v y

set_option maxHeartbeats 3200000 in
include hΩ hfin hφ hψ hη in
/-- **The weak divergence of a cut-off form on `X`.** -/
theorem weak_div_cutX {f : Fin n → X → ℂ}
    (hf : ∀ j, MemLp (f j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z))
    {v : X → ℂ} (hv : MemLp v 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z))
    (hT : ∀ u, NiceX hq u → ∑ j, ∫ z, pushF q (fun y => conj (dbarX hq j u y) *
        (wt (fun z => φ z - ψ z) (q y) * f j y)) z =
      ∫ z, pushF q (fun y => conj (u y) * (v y * (Real.exp (-(φ (q y) - 2 * ψ (q y))) : ℂ))) z)
    (u : X → ℂ) (hu : NiceX hq u) :
    ∑ j, ∫ z, pushF q (fun y => cutBX η f j y * dzX hq j u y) z =
      -∫ z, pushF q (fun y => cutWX hq φ ψ η f v y * u y) z := by
  classical
  have hw₂ : ContinuousOn (fun z => φ z - ψ z) Ω := hφ.continuousOn.sub hψ.continuousOn
  have hw₁ : ContinuousOn (fun z => φ z - 2 * ψ z) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  -- the weight `ρ = e^{φ-ψ}`
  set ρ : X → ℂ := fun y => (Real.exp (φ (q y) - ψ (q y)) : ℂ)
  have hρ : SmoothX hq ρ := smoothX_pullback hΩ hq (g := fun z => (Real.exp (φ z - ψ z) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn (hφ.sub hψ)))
  have hdρ : ∀ j y, dzX hq j ρ y = ρ y * dzJ j (phC fun w => φ w - ψ w) (q y) := by
    intro j y
    have hpb := dzX_pullback hΩ hq (fun z => (Real.exp (φ z - ψ z) : ℂ)) j y
    beta_reduce at hpb
    simp only [ρ]
    rw [hpb]
    have hzΩ := hΩ.mem_nhds (q y).2
    have hφd : DifferentiableAt ℝ φ (q y) :=
      (hφ.differentiableOn (by simp)).differentiableAt hzΩ
    have hψd : DifferentiableAt ℝ ψ (q y) :=
      (hψ.differentiableOn (by simp)).differentiableAt hzΩ
    have e1 : (fun z => (Real.exp (φ z - ψ z) : ℂ)) = wt fun w => ψ w - 1 * φ w := by
      funext z; simp only [wt]; congr 2; ring
    have e2 : (fun w => φ w - ψ w) = fun w => φ w - 1 * ψ w := by funext w; ring
    have hd1 : DifferentiableAt ℝ (fun w => ψ w - 1 * φ w) (q y) := hψd.sub (hφd.const_mul _)
    rw [e1, dzJ_wt' hd1 j, dzJ_phC_sub 1 hψd hφd j, e2,
      dzJ_phC_sub 1 hφd hψd j]
    simp only [ρ, wt, Complex.ofReal_one, one_mul]
    rw [show -(ψ (q y) - φ (q y)) = φ (q y) - ψ (q y) by ring]
    ring
  have hwρ : ∀ y, wt (fun z => φ z - ψ z) (q y) * ρ y = 1 := fun y => by
    simp only [wt, ρ]; rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  set G : X → ℂ := fun y => ρ y * (η y * u y)
  have hGs : SmoothX hq G := hρ.mul' hq (hη.1.mul' hq hu.1)
  have hGN : NiceX hq G := NiceX.mul_left hq hρ (NiceX.mul_left hq hη.1 hu)
  have hUN : NiceX hq fun y => conj (G y) := hGN.conj hq
  -- the pointwise identity
  have hpt : ∀ j y, conj (dbarX hq j (fun y => conj (G y)) y) *
      (wt (fun z => φ z - ψ z) (q y) * f j y) =
      cutBX η f j y * dzX hq j u y + f j y * cutCoefX hq φ ψ η j y * u y := by
    intro j y
    rw [dbarX_conj hq hGs, Complex.conj_conj,
      dzX_mul hΩ hq hρ (hη.1.mul' hq hu.1) j y, dzX_mul hΩ hq hη.1 hu.1 j y, hdρ]
    simp only [cutBX, cutCoefX]
    linear_combination (f j y * (dzJ j (phC fun w => φ w - ψ w) (q y) * η y * u y +
      dzX hq j η y * u y + η y * dzX hq j u y)) * hwρ y
  have hRpt : ∀ y, conj (conj (G y)) * (v y * (Real.exp (-(φ (q y) - 2 * ψ (q y))) : ℂ)) =
      v y * (η y * (Real.exp (ψ (q y)) : ℂ)) * u y := by
    intro y
    have he : Real.exp (φ (q y) - ψ (q y)) * Real.exp (-(φ (q y) - 2 * ψ (q y))) =
        Real.exp (ψ (q y)) := by rw [← Real.exp_add]; congr 1; ring
    have he' := congrArg (fun x : ℝ => (x : ℂ)) he
    simp only [Complex.ofReal_mul] at he'
    simp only [Complex.conj_conj, G, ρ]
    linear_combination (η y * u y * v y) * he'
  -- integrability
  have hint : ∀ (F : X → ℂ) (w' : (Fin n → ℂ) → ℝ), ContinuousOn w' Ω →
      MemLp F 2 (wmeasX hΩ hq hsurj hne w') → ∀ H : X → ℂ, NiceX hq H →
      Integrable (pushF q fun y => F y * H y) := fun F w' hw' hF H hH =>
    integrable_pushF_of_muX hΩ hq hfin hsurj hne
      (integrable_wmeasX_mul_niceX hΩ hq hfin hsurj hne hw' hF hH)
  have hcoef : ∀ j, SmoothX hq (cutCoefX hq φ ψ η j) := fun j =>
    (hη.1.dzX hΩ hq j).add hq (hη.1.mul' hq (smoothX_dzJ_phC hΩ hq (hφ.sub hψ) j))
  have hA : ∀ j, Integrable (pushF q fun y => cutBX η f j y * dzX hq j u y) := fun j => by
    have := hint _ _ hw₂ (hf j) _ (NiceX.mul_left hq hη.1 (hu.dzX hΩ hq j))
    refine this.congr (Eventually.of_forall fun z => ?_)
    congr 1; funext y; simp only [cutBX]; ring
  have hB : ∀ j, Integrable (pushF q fun y => f j y * cutCoefX hq φ ψ η j y * u y) := fun j => by
    have := hint _ _ hw₂ (hf j) _ (NiceX.mul_left hq (hcoef j) hu)
    refine this.congr (Eventually.of_forall fun z => ?_)
    congr 1; funext y; ring
  have hC : Integrable (pushF q fun y => v y * (η y * (Real.exp (ψ (q y)) : ℂ)) * u y) := by
    have hpull : SmoothX hq fun y => (Real.exp (ψ (q y)) : ℂ) :=
      smoothX_pullback hΩ hq (g := fun z => (Real.exp (ψ z) : ℂ))
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hψ))
    have := hint _ _ hw₁ hv _ (NiceX.mul_right hq (NiceX.mul_right hq hη hpull) hu.1)
    refine this.congr (Eventually.of_forall fun z => ?_)
    congr 1; funext y; ring
  have h := hT _ hUN
  have hL : ∀ j, ∫ z, pushF q (fun y => conj (dbarX hq j (fun y => conj (G y)) y) *
      (wt (fun z => φ z - ψ z) (q y) * f j y)) z =
      (∫ z, pushF q (fun y => cutBX η f j y * dzX hq j u y) z) +
        ∫ z, pushF q (fun y => f j y * cutCoefX hq φ ψ η j y * u y) z := fun j => by
    rw [← integral_add (hA j) (hB j)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← pushF_add hfin]
    congr 1; funext y; exact hpt j y
  have hR : ∫ z, pushF q (fun y => conj (conj (G y)) *
      (v y * (Real.exp (-(φ (q y) - 2 * ψ (q y))) : ℂ))) z =
      ∫ z, pushF q (fun y => v y * (η y * (Real.exp (ψ (q y)) : ℂ)) * u y) z := by
    congr 1; funext z; congr 1; funext y; exact hRpt y
  simp_rw [hL] at h
  rw [hR, Finset.sum_add_distrib] at h
  have hW : ∫ z, pushF q (fun y => cutWX hq φ ψ η f v y * u y) z =
      (∑ j, ∫ z, pushF q (fun y => f j y * cutCoefX hq φ ψ η j y * u y) z) -
        ∫ z, pushF q (fun y => v y * (η y * (Real.exp (ψ (q y)) : ℂ)) * u y) z := by
    rw [← integral_finsetSum _ fun j _ => hB j,
      ← integral_sub (integrable_finsetSum _ fun j _ => hB j) hC]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Finset.sum_apply]
    rw [← pushF_sum hfin, ← pushF_sub hfin]
    congr 1; funext y
    simp only [cutWX, sub_mul, Finset.sum_mul]
    ring
  rw [hW]
  linear_combination h

end weak

end RDom

end StableAdams.EtaleHomotopyType

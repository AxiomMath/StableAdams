module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.EstimateCompactSupport
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.L2NormSq
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate

@[expose] public section

/-!
# Hörmander's estimate on `X` for weakly closed forms in the domain of `ϑ₁₂`

Helpers:
* `lintegral_le_wmeasX`: comparison of weighted integrals from pointwise bounds;
* `VX_cut`: the weak `ϑ₁₂` of a cut-off form is `η v - e^{-ψ} ∑ⱼ fⱼ ∂ⱼη`;
* `pt_errorX`, `pt_cutCX`: the pointwise bounds of the cutoff errors.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hq in
/-- Comparison of weighted integrals on `X` from a pointwise bound. -/
lemma lintegral_le_wmeasX {w₁ w₂ : (Fin n → ℂ) → ℝ} (hw₁ : ContinuousOn w₁ Ω)
    (hw₂ : ContinuousOn w₂ Ω) {F g : X → ℝ}
    (h : ∀ y, F y * Real.exp (-w₁ (q y)) ≤ g y * Real.exp (-w₂ (q y))) :
    ∫⁻ y, ENNReal.ofReal (F y) ∂wmeasX hΩ hq hsurj hne w₁ ≤
      ∫⁻ y, ENNReal.ofReal (g y) ∂wmeasX hΩ hq hsurj hne w₂ := by
  rw [wmeasX, wmeasX,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (measurable_densX hq hw₁).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (measurable_densX hq hw₂).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_mono fun y => ?_
  simp only [Pi.mul_apply, densX]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [h y]

/-- `ϑ₁₂` of the cut-off form on `X`. -/
lemma VX_cut (φ ψ : (Fin n → ℂ) → ℝ) (η : X → ℂ) (f : Fin n → X → ℂ) (v : X → ℂ) (y : X) :
    VX q φ ψ (cutWX hq φ ψ η f v) (cutBX η f) y =
      η y * v y - (Real.exp (-ψ (q y)) : ℂ) * ∑ j, f j y * dzX hq j η y := by
  have he : (Real.exp (-ψ (q y)) : ℂ) * (Real.exp (ψ (q y)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hs : ∑ j, f j y * cutCoefX hq φ ψ η j y -
      ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * cutBX η f j y =
      ∑ j, f j y * dzX hq j η y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cutCoefX, cutBX]; ring
  simp only [VX, cutWX]
  rw [show ∀ a b c : ℂ, a - b - c = (a - c) - b from fun a b c => by ring, hs]
  linear_combination (η y * v y) * he

/-- Points near which the cutoff is not identically `1`. -/
def badX (η : X → ℂ) : Set X := {y | ¬ ∀ᶠ y' in 𝓝 y, η y' = 1}

lemma measurableSet_badX (η : X → ℂ) : MeasurableSet (badX η) :=
  (isOpen_setOfPred_eventually_nhds (p := fun y' => η y' = 1)).measurableSet.compl

include hΩ in
lemma pt_errorX {ψ : (Fin n → ℂ) → ℝ} {η : X → ℂ} {y : X}
    (hg : ∑ j, ‖dzX hq j η y‖ ^ 2 ≤ Real.exp (ψ (q y))) (f : Fin n → X → ℂ)
    (φ : (Fin n → ℂ) → ℝ) :
    ‖(Real.exp (-ψ (q y)) : ℂ) * ∑ j, f j y * dzX hq j η y‖ ^ 2 *
        Real.exp (-(φ (q y) - 2 * ψ (q y))) ≤
      (badX η).indicator (fun y => ∑ j, ‖f j y‖ ^ 2) y * Real.exp (-(φ (q y) - ψ (q y))) := by
  by_cases hz : y ∈ badX η
  · rw [indicator_of_mem hz]
    set S := ∑ j, ‖f j y‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcs := norm_sum_mul_sq_le (fun j => f j y) (fun j => dzX hq j η y)
    have hE : ‖(Real.exp (-ψ (q y)) : ℂ) * ∑ j, f j y * dzX hq j η y‖ ^ 2 =
        Real.exp (-ψ (q y)) ^ 2 * ‖∑ j, f j y * dzX hq j η y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hid : Real.exp (-ψ (q y)) ^ 2 * Real.exp (ψ (q y)) * Real.exp (-(φ (q y) - 2 * ψ (q y))) =
        Real.exp (-(φ (q y) - ψ (q y))) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hE]
    have hA := sq_nonneg (Real.exp (-ψ (q y)))
    have hB := (Real.exp_pos (-(φ (q y) - 2 * ψ (q y)))).le
    calc Real.exp (-ψ (q y)) ^ 2 * ‖∑ j, f j y * dzX hq j η y‖ ^ 2 *
          Real.exp (-(φ (q y) - 2 * ψ (q y)))
        ≤ Real.exp (-ψ (q y)) ^ 2 * (S * Real.exp (ψ (q y))) *
            Real.exp (-(φ (q y) - 2 * ψ (q y))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) hB
          exact hcs.trans (mul_le_mul_of_nonneg_left hg hS0)
      _ = S * Real.exp (-(φ (q y) - ψ (q y))) := by rw [← hid]; ring
  · have h0 : ∀ j, dzX hq j η y = 0 := fun j => dzX_of_eventually_one hΩ hq (not_not.1 hz) j
    simp only [h0, mul_zero, Finset.sum_const_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _) _) (Real.exp_pos _).le

include hΩ in
lemma pt_cutCX {φ ψ : (Fin n → ℂ) → ℝ} {η : X → ℂ} {y : X}
    (hg : ∑ j, ‖dbarX hq j η y‖ ^ 2 ≤ Real.exp (ψ (q y))) (f : Fin n → X → ℂ) :
    (∑ j, ∑ k, ‖cutCX hq η f j k y‖ ^ 2) * Real.exp (-φ (q y)) ≤
      (4 * (badX η).indicator (fun y => ∑ j, ‖f j y‖ ^ 2) y) *
        Real.exp (-(φ (q y) - ψ (q y))) := by
  by_cases hz : y ∈ badX η
  · rw [indicator_of_mem hz]
    set S := ∑ j, ‖f j y‖ ^ 2
    set b : Fin n → ℂ := fun j => dbarX hq j η y
    set T := ∑ j, ‖b j‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hterm : ∀ j k, ‖cutCX hq η f j k y‖ ^ 2 ≤
        2 * (‖f k y‖ ^ 2 * ‖b j‖ ^ 2) + 2 * (‖f j y‖ ^ 2 * ‖b k‖ ^ 2) := by
      intro j k
      have h2 : ‖cutCX hq η f j k y‖ ≤ ‖f k y * b j‖ + ‖f j y * b k‖ := norm_sub_le _ _
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [norm_mul, norm_mul] at h3
      nlinarith [sq_nonneg (‖f k y‖ * ‖b j‖ - ‖f j y‖ * ‖b k‖), norm_nonneg (f k y),
        norm_nonneg (b j)]
    have e1 : ∑ j, ∑ k, ‖f k y‖ ^ 2 * ‖b j‖ ^ 2 = S * T := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    have e2 : ∑ j, ∑ k, ‖f j y‖ ^ 2 * ‖b k‖ ^ 2 = S * T := (Finset.sum_mul_sum _ _ _ _).symm
    have hsum : ∑ j, ∑ k, ‖cutCX hq η f j k y‖ ^ 2 ≤ 4 * (S * T) := by
      calc ∑ j, ∑ k, ‖cutCX hq η f j k y‖ ^ 2
          ≤ ∑ j, ∑ k, (2 * (‖f k y‖ ^ 2 * ‖b j‖ ^ 2) + 2 * (‖f j y‖ ^ 2 * ‖b k‖ ^ 2)) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
        _ = 2 * ∑ j, ∑ k, ‖f k y‖ ^ 2 * ‖b j‖ ^ 2 + 2 * ∑ j, ∑ k, ‖f j y‖ ^ 2 * ‖b k‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 4 * (S * T) := by rw [e1, e2]; ring
    have hid : Real.exp (ψ (q y)) * Real.exp (-φ (q y)) = Real.exp (-(φ (q y) - ψ (q y))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hB := (Real.exp_pos (-φ (q y))).le
    calc (∑ j, ∑ k, ‖cutCX hq η f j k y‖ ^ 2) * Real.exp (-φ (q y))
        ≤ 4 * (S * Real.exp (ψ (q y))) * Real.exp (-φ (q y)) := by
          refine mul_le_mul_of_nonneg_right (hsum.trans ?_) hB
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hS0) (by norm_num)
      _ = 4 * S * Real.exp (-(φ (q y) - ψ (q y))) := by rw [← hid]; ring
  · have h0 : ∀ j, dbarX hq j η y = 0 := fun j =>
      dbarX_of_eventually_one hΩ hq (not_not.1 hz) j
    simp only [cutCX, h0, mul_zero, sub_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) _)) (Real.exp_pos _).le

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma eLpNorm_sq_eq_lintegral' {α : Type*} [MeasurableSpace α] (F : α → ℂ) (μ : Measure α)
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂μ := by
  rw [eLpNorm_two_sq F μ hF]
  congr 1; funext z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma sum_eLpNorm_sq_eq_lintegral' {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    {F : ι → α → ℂ} {μ : Measure α} (hF : ∀ i, AEStronglyMeasurable (F i) μ) :
    ∑ i, eLpNorm (F i) 2 μ ^ 2 = ∫⁻ z, ENNReal.ofReal (∑ i, ‖F i z‖ ^ 2) ∂μ := by
  simp_rw [eLpNorm_sq_eq_lintegral' _ _ (hF _)]
  rw [← lintegral_finsetSum' _ fun i _ =>
    ((hF i).norm.aemeasurable.pow_const 2).ennreal_ofReal]
  congr 1; funext z
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

include hΩ hfin in
lemma memLp_muX_mul_niceX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {F G : X → ℂ}
    (hF : MemLp F 2 (wmeasX hΩ hq hsurj hne w)) (hG : NiceX hq G) :
    MemLp (fun y => G y * F y) 2 (muX hΩ hq hsurj hne) := by
  obtain ⟨C, hC⟩ := hG.2.exists_bound_of_continuous (hG.1.continuous hΩ hq)
  have h1 : MemLp (fun y => G y * F y) 2 (wmeasX hΩ hq hsurj hne w) :=
    hF.of_le_mul (c := C)
      (((hG.1.continuous hΩ hq).aestronglyMeasurable).mul hF.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
  exact memLp_muX_of_wmeasX hΩ hq hfin hsurj hne hw h1 hG.2 fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

set_option maxHeartbeats 6400000 in
include hΩ hq hfin hsurj hne in
/-- **Hörmander's estimate on `X` on `Dom ϑ₁₂ ∩ ker ∂̄`.** -/
theorem estimate_closed_X {φ ψ γ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hγ : ContinuousOn γ Ω)
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 +
      Real.exp (-γ z) * Real.exp (ψ z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
    {η : ℕ → X → ℂ} (hη : ∀ m, NiceX hq (η m)) (hη1n : ∀ m y, ‖η m y‖ ≤ 1)
    (hη1s : ∀ m y, ‖1 - η m y‖ ≤ 1)
    (hηgz : ∀ m y, ∑ j, ‖dzX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hηgb : ∀ m y, ∑ j, ‖dbarX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hη1 : ∀ y, ∀ᶠ m in atTop, ∀ᶠ y' in 𝓝 y, η m y' = 1)
    {f : Fin n → X → ℂ} (hf : ∀ j, MemLp (f j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z))
    {v : X → ℂ} (hv : MemLp v 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z))
    (hT : ∀ u, NiceX hq u → ∑ j, ∫ z, pushF q (fun y => conj (dbarX hq j u y) *
        (wt (fun z => φ z - ψ z) (q y) * f j y)) z =
      ∫ z, pushF q (fun y => conj (u y) * (v y * (Real.exp (-(φ (q y) - 2 * ψ (q y))) : ℂ))) z)
    (hN : ∀ j k U, NiceX hq U →
      ∫ z, pushF q (fun y => f k y * dbarX hq j U y - f j y * dbarX hq k U y) z = 0) :
    ∑ j, eLpNorm (f j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2 ≤
      2 * eLpNorm v 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ^ 2 := by
  classical
  have hw₂ : ContinuousOn (fun z => φ z - ψ z) Ω := hφ.continuousOn.sub hψ.continuousOn
  have hw₁ : ContinuousOn (fun z => φ z - 2 * ψ z) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have hw₀ : ContinuousOn (fun z => φ z - ψ z + γ z) Ω := hw₂.add hγ
  -- the estimate for each cutoff
  have hest : ∀ m, ∑ j, eLpNorm (cutBX (η m) f j) 2
      (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2 ≤
      2 * eLpNorm (VX q φ ψ (cutWX hq φ ψ (η m) f v) (cutBX (η m) f)) 2
          (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ^ 2 +
        (1 / 2) * ∑ j, ∑ k, eLpNorm (cutCX hq (η m) f j k) 2 (wmeasX hΩ hq hsurj hne φ) ^ 2 := by
    intro m
    have hηN := hη m
    have hvan : ∀ y ∉ tsupport (η m), η m y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hdzv : ∀ j, ∀ y ∉ tsupport (η m), dzX hq j (η m) y = 0 := fun j y hy =>
      opX_eq_zero_of_notMem hΩ hq (isLocalOp_dzJ j) (fun z => by simp [dzJ]) hy
    have hdbv : ∀ j, ∀ y ∉ tsupport (η m), dbarX hq j (η m) y = 0 := fun j y hy =>
      opX_eq_zero_of_notMem hΩ hq (isLocalOp_dbarJ j)
        (fun z => dbarJ_of_eventually_zero j (Eventually.of_forall fun _ => rfl)) hy
    have hcoefN : ∀ j, NiceX hq (cutCoefX hq φ ψ (η m) j) := fun j => by
      refine ⟨(hηN.1.dzX hΩ hq j).add hq (hηN.1.mul' hq (smoothX_dzJ_phC hΩ hq (hφ.sub hψ) j)),
        HasCompactSupport.intro hηN.2 fun y hy => ?_⟩
      simp [cutCoefX, hdzv j y hy, hvan y hy]
    have hexpN : NiceX hq fun y => η m y * (Real.exp (ψ (q y)) : ℂ) :=
      NiceX.mul_right hq hηN (smoothX_pullback hΩ hq (g := fun z => (Real.exp (ψ z) : ℂ))
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hψ)))
    refine estimate_compact_X hΩ hq hfin hsurj hne hφ hψ hγ hpos hηN.2 (fun j => ?_)
      (fun j y hy => by simp [cutBX, hvan y hy]) ?_ (fun y hy => by
        simp [cutWX, cutCoefX, hvan y hy, hdzv _ y hy])
      (weak_div_cutX hΩ hq hfin hsurj hne hφ hψ hηN hf hv hT) (fun j k => ?_)
      (fun j k y hy => by simp [cutCX, hdbv _ y hy])
      (weak_dbar_cutX hΩ hq hfin hsurj hne hφ hψ hηN hf hN)
    · exact memLp_muX_mul_niceX hΩ hq hfin hsurj hne hw₂ (hf j) hηN
    · have e : cutWX hq φ ψ (η m) f v = fun y => (∑ j, cutCoefX hq φ ψ (η m) j y * f j y) -
          (η m y * (Real.exp (ψ (q y)) : ℂ)) * v y := by
        funext y; simp only [cutWX]; congr 1
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [e]
      exact (memLp_finsetSum _ fun j _ =>
        memLp_muX_mul_niceX hΩ hq hfin hsurj hne hw₂ (hf j) (hcoefN j)).sub
          (memLp_muX_mul_niceX hΩ hq hfin hsurj hne hw₁ hv hexpN)
    · have e : cutCX hq (η m) f j k = fun y => dbarX hq j (η m) y * f k y -
          dbarX hq k (η m) y * f j y := by
        funext y; simp only [cutCX]; ring
      rw [e]
      exact (memLp_muX_mul_niceX hΩ hq hfin hsurj hne hw₂ (hf k) (hηN.dbarX hΩ hq j)).sub
        (memLp_muX_mul_niceX hΩ hq hfin hsurj hne hw₂ (hf j) (hηN.dbarX hΩ hq k))
  set μ₂ := wmeasX hΩ hq hsurj hne fun z => φ z - ψ z
  set μ₁ := wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z
  set μ₀ := wmeasX hΩ hq hsurj hne φ
  set μ' := wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z
  set S : X → ℝ := fun y => ∑ j, ‖f j y‖ ^ 2
  have hS0 : ∀ y, 0 ≤ S y := fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
  set D : ℕ → ℝ≥0∞ := fun m => ∫⁻ y, ENNReal.ofReal ((badX (η m)).indicator S y) ∂μ₂
  -- `D m → 0`
  have hSint : ∫⁻ y, ENNReal.ofReal (S y) ∂μ₂ ≠ ⊤ := by
    rw [← sum_eLpNorm_sq_eq_lintegral' (fun j => (hf j).aestronglyMeasurable)]
    exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (hf j).ne
  have hSm : AEMeasurable S μ₂ := by
    have := Finset.aemeasurable_sum (μ := μ₂) Finset.univ
      fun j _ => (hf j).aestronglyMeasurable.norm.aemeasurable.pow_const 2
    convert this using 1
    funext y; simp [S]
  have hD : Tendsto D atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ₂)
      (F := fun m y => ENNReal.ofReal ((badX (η m)).indicator S y)) (f := fun _ => 0)
      (fun y => ENNReal.ofReal (S y))
      (fun m => (hSm.indicator (measurableSet_badX _)).ennreal_ofReal)
      (fun m => Eventually.of_forall fun y =>
        ENNReal.ofReal_le_ofReal (indicator_le_self' (fun y _ => hS0 y) y))
      hSint (Eventually.of_forall fun y => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hη1 y] with m hm
        have : y ∉ badX (η m) := not_not.2 hm
        simp [indicator_of_notMem this])
    simpa using this
  -- the error in `ϑ₁₂`
  set E : ℕ → X → ℂ := fun m y =>
    (Real.exp (-ψ (q y)) : ℂ) * ∑ j, f j y * dzX hq j (η m) y
  have hEm : ∀ m, AEStronglyMeasurable (E m) μ₁ := fun m => by
    have he : Continuous fun y : X => (Real.exp (-ψ (q y)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_comp_q hψ.continuousOn hq.continuous).neg)
    have hs : AEStronglyMeasurable (fun y => ∑ j, f j y * dzX hq j (η m) y) μ₁ := by
      have : (fun y => ∑ j, f j y * dzX hq j (η m) y) =
          ∑ j, fun y => f j y * dzX hq j (η m) y := by funext y; simp
      rw [this]
      exact Finset.aestronglyMeasurable_sum _ fun j _ =>
        ((hf j).aestronglyMeasurable.mono_ac ((withDensity_absolutelyContinuous _ _).trans
          (muX_ac_wmeasX hΩ hq hsurj hne hw₂))).mul
          (((hη m).1.dzX hΩ hq j).continuous hΩ hq).aestronglyMeasurable
    exact he.aestronglyMeasurable.mul hs
  have hEsq : ∀ m, eLpNorm (E m) 2 μ₁ ^ 2 ≤ D m := fun m => by
    rw [eLpNorm_sq_eq_lintegral' _ _ (hEm m)]
    exact lintegral_le_wmeasX hΩ hq hsurj hne hw₁ hw₂ fun y =>
      pt_errorX hΩ hq (hηgz m y) f φ
  have hE0 : Tendsto (fun m => eLpNorm (E m) 2 μ₁) atTop (𝓝 0) :=
    tendsto_zero_of_sq_le hEsq hD
  have hV : ∀ m, eLpNorm (VX q φ ψ (cutWX hq φ ψ (η m) f v) (cutBX (η m) f)) 2 μ₁ ≤
      eLpNorm v 2 μ₁ + eLpNorm (E m) 2 μ₁ := fun m => by
    have e : VX q φ ψ (cutWX hq φ ψ (η m) f v) (cutBX (η m) f) =
        (fun y => η m y * v y) - E m := by
      funext y; rw [VX_cut]; rfl
    rw [e]
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ le_rfl)
    refine eLpNorm_mono ((((hη m).1.continuous hΩ hq).aestronglyMeasurable).mul
      hv.aestronglyMeasurable) fun y => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη1n m y)
  -- the `∂̄` term
  have hC : ∀ m, ∑ j, ∑ k, eLpNorm (cutCX hq (η m) f j k) 2 μ₀ ^ 2 ≤ 4 * D m := fun m => by
    have hcm : ∀ p : Fin n × Fin n, AEStronglyMeasurable (cutCX hq (η m) f p.1 p.2) μ₀ := fun p => by
      have h1 : ∀ l (G : X → ℂ), Continuous G →
          AEStronglyMeasurable (fun y => f l y * G y) μ₀ := fun l G hG =>
        ((hf l).aestronglyMeasurable.mono_ac ((withDensity_absolutelyContinuous _ _).trans
          (muX_ac_wmeasX hΩ hq hsurj hne hw₂))).mul hG.aestronglyMeasurable
      exact (h1 p.2 _ (((hη m).1.dbarX hΩ hq p.1).continuous hΩ hq)).sub
        (h1 p.1 _ (((hη m).1.dbarX hΩ hq p.2).continuous hΩ hq))
    have e1 : ∑ j, ∑ k, eLpNorm (cutCX hq (η m) f j k) 2 μ₀ ^ 2 =
        ∑ p : Fin n × Fin n, eLpNorm (cutCX hq (η m) f p.1 p.2) 2 μ₀ ^ 2 :=
      (Fintype.sum_prod_type' (fun j k => eLpNorm (cutCX hq (η m) f j k) 2 μ₀ ^ 2)).symm
    rw [e1, sum_eLpNorm_sq_eq_lintegral' hcm]
    have e2 : ∀ y, ∑ p : Fin n × Fin n, ‖cutCX hq (η m) f p.1 p.2 y‖ ^ 2 =
        ∑ j, ∑ k, ‖cutCX hq (η m) f j k y‖ ^ 2 := fun y =>
      Fintype.sum_prod_type' (fun j k => ‖cutCX hq (η m) f j k y‖ ^ 2)
    simp_rw [e2]
    refine (lintegral_le_wmeasX hΩ hq hsurj hne hφ.continuousOn hw₂
      (g := fun y => 4 * (badX (η m)).indicator S y)
      fun y => pt_cutCX hΩ hq (hηgb m y) f).trans (le_of_eq ?_)
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    norm_num
    rfl
  -- the right side tends to `2 ‖v‖²`
  have hR : Tendsto (fun m => 2 * (eLpNorm v 2 μ₁ + eLpNorm (E m) 2 μ₁) ^ 2 +
      (1 / 2) * (4 * D m)) atTop (𝓝 (2 * eLpNorm v 2 μ₁ ^ 2)) := by
    have h1 : Tendsto (fun m => (eLpNorm v 2 μ₁ + eLpNorm (E m) 2 μ₁) ^ 2) atTop
        (𝓝 (eLpNorm v 2 μ₁ ^ 2)) := by
      have := ((ENNReal.continuous_pow 2).tendsto _).comp
        ((tendsto_const_nhds (x := eLpNorm v 2 μ₁)).add hE0)
      simpa [Function.comp_def] using this
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hD
      (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))) (Or.inr (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤))
    have h3 := (ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).add h2
    simpa using h3
  have hLR : ∀ m, ∑ j, eLpNorm (cutBX (η m) f j) 2 μ' ^ 2 ≤
      2 * (eLpNorm v 2 μ₁ + eLpNorm (E m) 2 μ₁) ^ 2 + (1 / 2) * (4 * D m) := fun m =>
    (hest m).trans (by gcongr; exacts [hV m, hC m])
  -- Fatou
  have hac : ∀ (F : X → ℂ), AEStronglyMeasurable F μ₂ → AEStronglyMeasurable F μ' :=
    fun F hF => (hF.mono_ac (muX_ac_wmeasX hΩ hq hsurj hne hw₂)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hbm : ∀ m j, AEStronglyMeasurable (cutBX (η m) f j) μ' := fun m j =>
    (((hη m).1.continuous hΩ hq).aestronglyMeasurable).mul (hac _ (hf j).aestronglyMeasurable)
  have hA : ∑ j, eLpNorm (f j) 2 μ' ^ 2 ≤
      liminf (fun m => ∑ j, eLpNorm (cutBX (η m) f j) 2 μ' ^ 2) atTop := by
    rw [sum_eLpNorm_sq_eq_lintegral' fun j => hac _ (hf j).aestronglyMeasurable]
    simp_rw [sum_eLpNorm_sq_eq_lintegral' (hbm _)]
    have hpt : ∀ y, ENNReal.ofReal (∑ j, ‖f j y‖ ^ 2) =
        liminf (fun m => ENNReal.ofReal (∑ j, ‖cutBX (η m) f j y‖ ^ 2)) atTop := by
      intro y
      have hev : (fun m => ENNReal.ofReal (∑ j, ‖cutBX (η m) f j y‖ ^ 2)) =ᶠ[atTop]
          fun _ => ENNReal.ofReal (∑ j, ‖f j y‖ ^ 2) := by
        filter_upwards [hη1 y] with m hm
        simp [cutBX, hm.self_of_nhds]
      rw [Filter.liminf_congr hev, liminf_const]
    calc ∫⁻ y, ENNReal.ofReal (∑ j, ‖f j y‖ ^ 2) ∂μ'
        = ∫⁻ y, liminf (fun m => ENNReal.ofReal (∑ j, ‖cutBX (η m) f j y‖ ^ 2)) atTop ∂μ' :=
          lintegral_congr hpt
      _ ≤ _ := lintegral_liminf_le' fun m =>
          (Finset.aemeasurable_sum Finset.univ fun j _ =>
            ((hbm m j).norm.aemeasurable.pow_const 2)).ennreal_ofReal |>.congr
            (Eventually.of_forall fun y => by simp)
  calc ∑ j, eLpNorm (f j) 2 μ' ^ 2
      ≤ liminf (fun m => ∑ j, eLpNorm (cutBX (η m) f j) 2 μ' ^ 2) atTop := hA
    _ ≤ liminf (fun m => 2 * (eLpNorm v 2 μ₁ + eLpNorm (E m) 2 μ₁) ^ 2 +
          (1 / 2) * (4 * D m)) atTop :=
        liminf_le_liminf (Eventually.of_forall hLR)
    _ = 2 * eLpNorm v 2 μ₁ ^ 2 := hR.liminf_eq

end RDom

end StableAdams.EtaleHomotopyType

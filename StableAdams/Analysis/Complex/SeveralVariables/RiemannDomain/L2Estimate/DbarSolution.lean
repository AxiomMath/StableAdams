module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ClosedForms
public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedWeight
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.InnerProductSpace.RieszSolution
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.EstimateClosedForm
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Hörmander's `L²` existence theorem on `X`

* `sum_integral_conj_dbarX`: `ϑ₁₂` is the formal adjoint of `∂̄` on test forms on `X`.
* `proj_estimate_X`: the projection `a` of a test form `f` onto the closed forms satisfies
  `∑ⱼ ‖aⱼ‖²_{φ-ψ+γ} ≤ 2 ‖ϑ₁₂ f‖²_{φ-2ψ}`.
* `exists_L2_dbar_X`: for `g` weakly closed with `∑ⱼ ‖gⱼ‖²_{φ-ψ-γ} = G`, there is `u` with
  `‖u‖_{φ-2ψ} ≤ √(2G)` and `⟪u, ϑ₁₂ f⟫ = ⟪g, f⟫` for all test forms `f`.
* `exists_weak_dbar_X`: weak solutions of `∂̄u = ∂̄h` for test functions `h` on `X`.

The positivity hypothesis is `(2|∂ψ|² + e^{-γ} e^{ψ}) |t|² ≤ ∑ φ_{jk̄} tⱼ t̄ₖ`, i.e. Hörmander's
estimate with the variable constant `c = e^{-γ}`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hfin hsurj in
/-- **`ϑ₁₂` is the formal adjoint of `∂̄` on `X`.** -/
lemma sum_integral_conj_dbarX {φ₁ φ₂ : (Fin n → ℂ) → ℝ} (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω)
    {u : X → ℂ} (hu : NiceX hq u) {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    ∑ j, ∫ z, pushF q (fun y => conj (dbarX hq j u y) * (wt φ₂ (q y) * f j y)) z =
      ∫ z, pushF q (fun y => conj (u y) *
        (theta12X hq φ₁ φ₂ f y * (Real.exp (-φ₁ (q y)) : ℂ))) z := by
  have hH : ∀ j, NiceX hq fun y => wt φ₂ (q y) * f j y := fun j =>
    NiceX.mul_left hq (smoothX_wt hΩ hq hφ₂) (hf j)
  have step1 : ∀ j, ∫ z, pushF q (fun y => conj (dbarX hq j u y) * (wt φ₂ (q y) * f j y)) z =
      -∫ z, pushF q (fun y => conj (u y) * dzX hq j (fun y => wt φ₂ (q y) * f j y) y) z := by
    intro j
    have h := integral_pushF_mul_dzX hΩ hq hfin hsurj (F := fun y => conj (u y))
      (G := fun y => wt φ₂ (q y) * f j y) (hu.1.conj hq) (hH j).1 (Or.inr (hH j).2) j
    rw [h, neg_neg]
    congr 1; funext z; congr 1; funext y
    rw [dzX_conj hq hu.1 j y]
  have hI : ∀ j, Integrable (pushF q fun y =>
      conj (u y) * dzX hq j (fun y => wt φ₂ (q y) * f j y) y) := fun j =>
    integrable_pushF hΩ hq hfin hsurj (NiceX.mul_right hq (NiceX.conj hq hu)
      ((hH j).1.dzX hΩ hq j))
  rw [Finset.sum_congr rfl fun j _ => step1 j, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun j _ => hI j, ← integral_neg]
  congr 1; funext z
  rw [← pushF_sum hfin, ← pushF_neg hfin]
  congr 1; funext y
  have he : wtInv φ₁ (q y) * (Real.exp (-φ₁ (q y)) : ℂ) = 1 := by
    simp only [wtInv]; rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hs : ∑ j, conj (u y) * dzX hq j (fun y => wt φ₂ (q y) * f j y) y =
      conj (u y) * ∑ j, dzX hq j (fun y => wt φ₂ (q y) * f j y) y := (Finset.mul_sum _ _ _).symm
  simp only [theta12X]
  linear_combination (conj (u y) * ∑ j, dzX hq j (fun y => wt φ₂ (q y) * f j y) y) * he - hs

variable {φ ψ γ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
  (hγ : ContinuousOn γ Ω)

set_option maxHeartbeats 1600000 in
include hφ hψ hγ in
/-- **The a priori estimate for the projection onto the closed forms on `X`.** -/
theorem proj_estimate_X
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 +
      Real.exp (-γ z) * Real.exp (ψ z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
    {η : ℕ → X → ℂ} (hη : ∀ m, NiceX hq (η m)) (hη1n : ∀ m y, ‖η m y‖ ≤ 1)
    (hη1s : ∀ m y, ‖1 - η m y‖ ≤ 1)
    (hηgz : ∀ m y, ∑ j, ‖dzX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hηgb : ∀ m y, ∑ j, ‖dbarX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hη1 : ∀ y, ∀ᶠ m in atTop, ∀ᶠ y' in 𝓝 y, η m y' = 1)
    [(closedFormsX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ)).HasOrthogonalProjection]
    (f : testFormsX hq) :
    (∀ j, MemLp ((closedFormsX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ)).starProjection
        (iotaLX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ).continuousOn f) j : X → ℂ) 2
        (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z)) ∧
      ∑ j, (eLpNorm ((closedFormsX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ)).starProjection
        (iotaLX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ).continuousOn f) j : X → ℂ) 2
          (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z)).toReal ^ 2 ≤
        2 * ‖thetaLX hΩ hq hfin hsurj hne (contDiffOn_w1 hφ hψ) (contDiffOn_w2 hφ hψ) f‖ ^ 2 := by
  classical
  have hφ₁ := contDiffOn_w1 hφ hψ
  have hφ₂ := contDiffOn_w2 hφ hψ
  set N := closedFormsX hΩ hq hfin hsurj hne hφ₂
  set ι := iotaLX hΩ hq hfin hsurj hne hφ₂.continuousOn
  set a := N.starProjection (ι f)
  have ha : a ∈ N := Submodule.starProjection_apply_mem N _
  set F : Fin n → X → ℂ := fun j => (a j : X → ℂ)
  have hF : ∀ j, MemLp (F j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z) :=
    fun j => Lp.memLp (a j)
  have hθ := NiceX.theta12X hΩ hq hφ₁ hφ₂ f.2
  have hv := memLp_wmeasX_niceX hΩ hq hfin hsurj hne hθ hφ₁.continuousOn
  have hT : ∀ u, NiceX hq u → ∑ j, ∫ z, pushF q (fun y => conj (dbarX hq j u y) *
      (wt (fun z => φ z - ψ z) (q y) * F j y)) z =
      ∫ z, pushF q (fun y => conj (u y) *
        (theta12X hq (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) f.1 y *
          (Real.exp (-(φ (q y) - 2 * ψ (q y))) : ℂ))) z := by
    intro u hu
    have h1 : ∀ j, ∫ z, pushF q (fun y => conj (dbarX hq j u y) *
        (wt (fun z => φ z - ψ z) (q y) * F j y)) z = ⟪(ι (dbarFormX hΩ hq hu)) j, a j⟫_ℂ :=
      fun j => (inner_toLpX hΩ hq hfin hsurj hne hφ₂.continuousOn (G := dbarX hq j u)
        (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (NiceX.dbarX hΩ hq hu j) hφ₂.continuousOn)
        (a j)).symm
    have h2 : ∀ j, ⟪(ι (dbarFormX hΩ hq hu)) j, (ι f) j⟫_ℂ =
        ∫ z, pushF q (fun y => conj (dbarX hq j u y) *
          (wt (fun z => φ z - ψ z) (q y) * f.1 j y)) z := fun j =>
      inner_toLp_toLpX hΩ hq hfin hsurj hne hφ₂.continuousOn (G := dbarX hq j u) (F := f.1 j)
        (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (NiceX.dbarX hΩ hq hu j) hφ₂.continuousOn)
        (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (f.2 j) hφ₂.continuousOn)
    simp_rw [h1]
    rw [← PiLp.inner_apply, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (iotaLX_dbar_mem hΩ hq hfin hsurj hne hφ₂ hu),
      PiLp.inner_apply]
    exact (Finset.sum_congr rfl fun j _ => h2 j).trans
      (sum_integral_conj_dbarX hΩ hq hfin hsurj hφ₂ hu f.2)
  have hN := closedFormsX_integral hΩ hq hfin hsurj hne hφ₂ ha
  have key := estimate_closed_X hΩ hq hfin hsurj hne hφ hψ hγ hpos hη hη1n hη1s hηgz hηgb hη1
    hF hv hT hN
  have hvt : eLpNorm (theta12X hq (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) f.1) 2
      (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ≠ ⊤ := hv.ne
  have hRt : 2 * eLpNorm (theta12X hq (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) f.1) 2
      (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hvt)
  have hfinj : ∀ j, eLpNorm (F j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ≠ ⊤ := by
    intro j hj
    have h1 : eLpNorm (F j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2 ≤
        ∑ i, eLpNorm (F i) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2 :=
      Finset.single_le_sum (f := fun i => eLpNorm (F i) 2
        (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2) (fun i _ => zero_le)
        (Finset.mem_univ j)
    rw [hj] at h1
    exact hRt (top_le_iff.1 ((show (⊤ : ℝ≥0∞) ≤ ⊤ ^ 2 by simp).trans (h1.trans key)))
  have hFm : ∀ j, AEStronglyMeasurable (F j) (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) :=
    fun j => aestronglyMeasurable_wmeasX hΩ hq hsurj hne
      ((Lp.aestronglyMeasurable (a j)).mono_ac (muX_ac_wmeasX hΩ hq hsurj hne hφ₂.continuousOn))
  refine ⟨fun j => lt_top_iff_ne_top.2 (hfinj j), ?_⟩
  have hreal := ENNReal.toReal_mono hRt key
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.pow_ne_top (hfinj j)), ENNReal.toReal_mul,
    ENNReal.toReal_pow] at hreal
  have hnt : ‖thetaLX hΩ hq hfin hsurj hne hφ₁ hφ₂ f‖ = (eLpNorm (theta12X hq
      (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) f.1) 2
      (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z)).toReal := Lp.norm_toLp _ hv
  rw [hnt]
  simpa [ENNReal.toReal_pow] using hreal

set_option maxHeartbeats 1600000 in
include hφ hψ hγ in
/-- **Hörmander's `L²` existence theorem on `X`**, with the variable constant `c = e^{-γ}`. -/
theorem exists_L2_dbar_X
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 +
      Real.exp (-γ z) * Real.exp (ψ z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
    {η : ℕ → X → ℂ} (hη : ∀ m, NiceX hq (η m)) (hη1n : ∀ m y, ‖η m y‖ ≤ 1)
    (hη1s : ∀ m y, ‖1 - η m y‖ ≤ 1)
    (hηgz : ∀ m y, ∑ j, ‖dzX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hηgb : ∀ m y, ∑ j, ‖dbarX hq j (η m) y‖ ^ 2 ≤ Real.exp (ψ (q y)))
    (hη1 : ∀ y, ∀ᶠ m in atTop, ∀ᶠ y' in 𝓝 y, η m y' = 1)
    {g : PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z))}
    (hg : g ∈ closedFormsX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ))
    (hgγ : ∀ j, MemLp (g j : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z)) :
    ∃ u : Lp ℂ 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z),
      ‖u‖ ≤ Real.sqrt (2 * ∑ j, (eLpNorm (g j : X → ℂ) 2
        (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z)).toReal ^ 2) ∧
      ∀ f : testFormsX hq, ⟪u, thetaLX hΩ hq hfin hsurj hne (contDiffOn_w1 hφ hψ)
          (contDiffOn_w2 hφ hψ) f⟫_ℂ =
        ⟪g, iotaLX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ).continuousOn f⟫_ℂ := by
  classical
  have := hasOrthogonalProjection_closedFormsX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ)
  set Gm := ∑ j, (eLpNorm (g j : X → ℂ) 2
    (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z)).toReal ^ 2
  refine exists_riesz_solution _ _ g (Real.sqrt_nonneg _) fun f => ?_
  set N := closedFormsX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ)
  set ι := iotaLX hΩ hq hfin hsurj hne (contDiffOn_w2 hφ hψ).continuousOn
  set θ := thetaLX hΩ hq hfin hsurj hne (contDiffOn_w1 hφ hψ) (contDiffOn_w2 hφ hψ)
  set a := N.starProjection (ι f)
  obtain ⟨ham, hab⟩ := proj_estimate_X hΩ hq hfin hsurj hne hφ hψ hγ hpos hη hη1n hη1s hηgz
    hηgb hη1 f
  have hP : ⟪g, ι f⟫_ℂ = ⟪g, a⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hg]
  set A : Fin n → ℝ := fun j => (eLpNorm (g j : X → ℂ) 2
    (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z - γ z)).toReal
  set B : Fin n → ℝ := fun j => (eLpNorm (a j : X → ℂ) 2
    (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z)).toReal
  have hj : ∀ j, ‖⟪g j, a j⟫_ℂ‖ ≤ A j * B j := fun j =>
    norm_inner_le_twisted hΩ hq hfin hsurj hne (w := fun z => φ z - ψ z)
      (contDiffOn_w2 hφ hψ).continuousOn hγ (g j) (a j) (hgγ j) (ham j)
  have hB : Real.sqrt (∑ j, B j ^ 2) ≤ Real.sqrt 2 * ‖θ f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (θ f)), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hab
  rw [hP, PiLp.inner_apply]
  calc ‖∑ j, ⟪g j, a j⟫_ℂ‖ ≤ ∑ j, ‖⟪g j, a j⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ j, A j * B j := Finset.sum_le_sum fun j _ => hj j
    _ ≤ Real.sqrt (∑ j, A j ^ 2) * Real.sqrt (∑ j, B j ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt Gm * (Real.sqrt 2 * ‖θ f‖) :=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Gm) * ‖θ f‖ := by
        rw [Real.sqrt_mul (by norm_num)]; ring

end RDom

end StableAdams.EtaleHomotopyType

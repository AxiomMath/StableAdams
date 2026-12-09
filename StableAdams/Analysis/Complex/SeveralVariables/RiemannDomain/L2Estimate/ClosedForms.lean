module

public import Mathlib.MeasureTheory.Function.L2Space
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedWeight
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.EstimateCompactSupport
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Hörmander's `L²` existence theorem on a finite covering `q : X → Ω`

The Hilbert spaces are `H₁ = L²(X, e^{-(φ-2ψ)∘q})` and `H₂ = ⊕ⱼ L²(X, e^{-(φ-ψ)∘q})`.
`ϑ₁₂` on test forms on `X` is a linear map `testFormsX → H₁`, and `closedFormsX ⊆ H₂` is the
closed subspace of weakly `∂̄`-closed forms.

* `proj_estimate_X`: the projection of a test form onto `closedFormsX` satisfies the estimate of
  `estimate_closed_X`, with `c = e^{-γ}`.
* `exists_L2_dbar_X`: for `g ∈ closedFormsX` with `∫ |g|² e^{γ-(φ-ψ)} < ∞` there is `u ∈ H₁` with
  `‖u‖² ≤ 2 ∫ |g|² e^{γ-(φ-ψ)}` and `⟪u, ϑ₁₂ f⟫ = ⟪g, f⟫` for all test forms `f`.
* `exists_weak_dbar_X`: the weak solution of `∂̄u = ∂̄h` for test functions `h` on `X`.

This follows Hörmander, *An introduction to complex analysis in several variables*,
Lemma 4.1.1 and Theorem 4.2.2.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

section xcalc

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

lemma smoothX_const (c : ℂ) : SmoothX hq fun _ : X => c := fun _ => contDiffAt_const

lemma NiceX.add {F G : X → ℂ} (hF : NiceX hq F) (hG : NiceX hq G) :
    NiceX hq fun x => F x + G x :=
  ⟨hF.1.add hq hG.1, hF.2.add hG.2⟩

lemma NiceX.zero : NiceX hq fun _ : X => (0 : ℂ) :=
  ⟨smoothX_const hq 0, HasCompactSupport.zero⟩

lemma NiceX.const_mul {F : X → ℂ} (hF : NiceX hq F) (c : ℂ) : NiceX hq fun x => c * F x :=
  NiceX.mul_left hq (smoothX_const hq c) hF

lemma dzX_add {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) (j : Fin n) (x : X) :
    dzX hq j (fun y => F y + G y) x = dzX hq j F x + dzX hq j G x := by
  show dzJ j (fun z => lift hq F x z + lift hq G x z) (q x : Fin n → ℂ) =
    dzJ j (lift hq F x) (q x : Fin n → ℂ) + dzJ j (lift hq G x) (q x : Fin n → ℂ)
  exact dzJ_add' j ((hF x).differentiableAt (by simp)) ((hG x).differentiableAt (by simp))

lemma dzX_const_mul {F : X → ℂ} (hF : SmoothX hq F) (c : ℂ) (j : Fin n) (x : X) :
    dzX hq j (fun y => c * F y) x = c * dzX hq j F x := by
  show dzJ j (fun z => c * lift hq F x z) (q x : Fin n → ℂ) =
    c * dzJ j (lift hq F x) (q x : Fin n → ℂ)
  exact dzJ_const_mul' j c ((hF x).differentiableAt (by simp))

include hΩ in
/-- **`∂̄ⱼ` and `∂̄ₖ` commute on `X`.** -/
lemma dbarX_comm {U : X → ℂ} (hU : SmoothX hq U) (j k : Fin n) (x : X) :
    dbarX hq j (dbarX hq k U) x = dbarX hq k (dbarX hq j U) x := by
  obtain ⟨V, hVo, hxV, hV⟩ := hU.exists_contDiffOn hΩ hq x
  change SCV.dbarJ j (lift hq (dbarX hq k U) x) (q x : Fin n → ℂ) =
    SCV.dbarJ k (lift hq (dbarX hq j U) x) (q x : Fin n → ℂ)
  rw [dbarJ_congr j (lift_dbarX hΩ hq k U x), dbarJ_congr k (lift_dbarX hΩ hq j U x)]
  exact dbarJ_comm hVo hV hxV j k

include hΩ in
lemma theta12X_add {φ₁ φ₂ : (Fin n → ℂ) → ℝ} (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω)
    {f g : Fin n → X → ℂ} (hf : ∀ j, SmoothX hq (f j)) (hg : ∀ j, SmoothX hq (g j)) (x : X) :
    theta12X hq φ₁ φ₂ (f + g) x = theta12X hq φ₁ φ₂ f x + theta12X hq φ₁ φ₂ g x := by
  simp only [theta12X]
  have e : ∀ j, dzX hq j (fun y => wt φ₂ (q y) * (f + g) j y) x =
      dzX hq j (fun y => wt φ₂ (q y) * f j y) x + dzX hq j (fun y => wt φ₂ (q y) * g j y) x :=
    fun j => by
      have : (fun y => wt φ₂ (q y) * (f + g) j y) =
          fun y => wt φ₂ (q y) * f j y + wt φ₂ (q y) * g j y := by
        funext y; simp [mul_add]
      rw [this, dzX_add hq ((smoothX_wt hΩ hq hφ₂).mul' hq (hf j))
        ((smoothX_wt hΩ hq hφ₂).mul' hq (hg j))]
  simp only [e, Finset.sum_add_distrib]
  ring

include hΩ in
lemma theta12X_smul {φ₁ φ₂ : (Fin n → ℂ) → ℝ} (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω)
    {f : Fin n → X → ℂ} (hf : ∀ j, SmoothX hq (f j)) (c : ℂ) (x : X) :
    theta12X hq φ₁ φ₂ (c • f) x = c * theta12X hq φ₁ φ₂ f x := by
  simp only [theta12X]
  have e : ∀ j, dzX hq j (fun y => wt φ₂ (q y) * (c • f) j y) x =
      c * dzX hq j (fun y => wt φ₂ (q y) * f j y) x := fun j => by
    have : (fun y => wt φ₂ (q y) * (c • f) j y) = fun y => c * (wt φ₂ (q y) * f j y) := by
      funext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, dzX_const_mul hq ((smoothX_wt hΩ hq hφ₂).mul' hq (hf j))]
  simp only [e, ← Finset.mul_sum]
  ring

lemma smoothX_wtInv {φ : (Fin n → ℂ) → ℝ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    SmoothX hq fun y => wtInv φ (q y) :=
  smoothX_pullback hΩ hq (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Real.contDiff_exp.comp_contDiffOn hφ))

include hΩ in
lemma NiceX.theta12X {φ₁ φ₂ : (Fin n → ℂ) → ℝ} (hφ₁ : ContDiffOn ℝ ∞ φ₁ Ω)
    (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω) {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    NiceX hq (theta12X hq φ₁ φ₂ f) :=
  NiceX.neg hq (NiceX.mul_left hq (smoothX_wtInv hq hΩ hφ₁) (NiceX.sum hq _ fun j =>
    NiceX.dzX hΩ hq (NiceX.mul_left hq (smoothX_wt hΩ hq hφ₂) (hf j)) j))

end xcalc

section meas

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hq hfin in
/-- **Weighted integrals on `X` as integrals of fibre sums.** -/
lemma integral_wmeasX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {F : X → ℂ}
    (hF : Integrable F (wmeasX hΩ hq hsurj hne w)) :
    ∫ y, F y ∂wmeasX hΩ hq hsurj hne w = ∫ z, pushF q (fun y => wt w (q y) * F y) z := by
  have hm := measurable_densX hq hw
  have hlt : ∀ᵐ y ∂muX hΩ hq hsurj hne, densX q w y < ⊤ :=
    Eventually.of_forall fun y => ENNReal.ofReal_lt_top
  have hF' := (integrable_withDensity_iff_integrable_smul' hm hlt).1 hF
  rw [wmeasX, integral_withDensity_eq_integral_toReal_smul hm hlt]
  have e : ∀ y, (densX q w y).toReal • F y = wt w (q y) * F y := fun y => by
    simp only [densX, wt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  simp_rw [e] at hF' ⊢
  exact integral_muX hΩ hq hfin hsurj hne hF'

include hΩ hfin in
lemma memLp_wmeasX_niceX {F : X → ℂ} (hF : NiceX hq F) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) : MemLp F 2 (wmeasX hΩ hq hsurj hne w) :=
  lt_top_iff_ne_top.2 (eLpNorm_niceX_ne_top hΩ hq hfin hsurj hne hF hw)

include hΩ hq hfin in
/-- The weighted inner product on `X` as an integral of fibre sums. -/
lemma inner_toLpX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {G : X → ℂ}
    (hG : MemLp G 2 (wmeasX hΩ hq hsurj hne w)) (F : Lp ℂ 2 (wmeasX hΩ hq hsurj hne w)) :
    ⟪hG.toLp G, F⟫_ℂ = ∫ z, pushF q (fun y => conj (G y) * (wt w (q y) * F y)) z := by
  rw [MeasureTheory.L2.inner_def]
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hG.toLp G) F
  have h1 : (fun y => ⟪(hG.toLp G) y, F y⟫_ℂ) =ᵐ[wmeasX hΩ hq hsurj hne w]
      fun y => conj (G y) * F y :=
    hG.coeFn_toLp.mono fun y hy => by simp only [RCLike.inner_apply, hy]; ring
  rw [integral_congr_ae h1, integral_wmeasX hΩ hq hfin hsurj hne hw (hi.congr h1)]
  congr 1; funext z; congr 1; funext y; ring

include hΩ hq hfin in
lemma integral_pushF_congr_wmeasX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω)
    {G F F' : X → ℂ} (h : F =ᵐ[wmeasX hΩ hq hsurj hne w] F') :
    ∫ z, pushF q (fun y => G y * F y) z = ∫ z, pushF q (fun y => G y * F' y) z := by
  have h' : F =ᵐ[muX hΩ hq hsurj hne] F' := (muX_ac_wmeasX hΩ hq hsurj hne hw).ae_le h
  refine integral_congr_ae (pushF_congr_ae hΩ hq hfin hsurj hne ?_)
  filter_upwards [h'] with y hy
  rw [hy]

include hΩ hq hfin in
lemma inner_toLp_toLpX {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) {G F : X → ℂ}
    (hG : MemLp G 2 (wmeasX hΩ hq hsurj hne w)) (hF : MemLp F 2 (wmeasX hΩ hq hsurj hne w)) :
    ⟪hG.toLp G, hF.toLp F⟫_ℂ = ∫ z, pushF q (fun y => conj (G y) * (wt w (q y) * F y)) z := by
  rw [inner_toLpX hΩ hq hfin hsurj hne hw hG]
  have h := integral_pushF_congr_wmeasX hΩ hq hfin hsurj hne hw
    (G := fun y => conj (G y) * wt w (q y)) hF.coeFn_toLp
  simp only [mul_assoc] at h
  exact h

include hq hfin in
/-- **Twisting by `e^{r/2}` shifts the weight.** -/
lemma eLpNorm_exp_mul {w r : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) (hr : ContinuousOn r Ω)
    {F : X → ℂ} (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne)) :
    eLpNorm (fun y => (Real.exp (r (q y) / 2) : ℂ) * F y) 2 (wmeasX hΩ hq hsurj hne w) =
      eLpNorm F 2 (wmeasX hΩ hq hsurj hne fun z => w z - r z) := by
  have hm : AEStronglyMeasurable (fun y => (Real.exp (r (q y) / 2) : ℂ) * F y)
      (muX hΩ hq hsurj hne) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_comp_q hr hq.continuous).div_const 2))).aestronglyMeasurable).mul hF
  suffices hsq : eLpNorm (fun y => (Real.exp (r (q y) / 2) : ℂ) * F y) 2
      (wmeasX hΩ hq hsurj hne w) ^ 2 = eLpNorm F 2 (wmeasX hΩ hq hsurj hne fun z => w z - r z) ^ 2 by
    calc eLpNorm (fun y => (Real.exp (r (q y) / 2) : ℂ) * F y) 2 (wmeasX hΩ hq hsurj hne w)
        = (eLpNorm (fun y => (Real.exp (r (q y) / 2) : ℂ) * F y) 2
            (wmeasX hΩ hq hsurj hne w) ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) :=
          (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
      _ = (eLpNorm F 2 (wmeasX hΩ hq hsurj hne fun z => w z - r z) ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) := by
          rw [hsq]
      _ = _ := ENNReal.pow_rpow_inv_natCast two_ne_zero _
  rw [eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw hm,
    eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne (w := fun z => w z - r z) (hw.sub hr) hF]
  congr 1; funext z; congr 1; funext y
  congr 1
  have e : Real.exp (r (q y) / 2) ^ 2 * Real.exp (-w (q y)) = Real.exp (-(w (q y) - r (q y))) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  linear_combination ‖F y‖ ^ 2 * e

include hΩ hq hfin in
/-- **Weighted Cauchy–Schwarz**: `|⟪g, a⟫_w| ≤ ‖g‖_{w-γ} ‖a‖_{w+γ}`. -/
lemma norm_inner_le_twisted {w γ : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω)
    (hγ : ContinuousOn γ Ω) (g a : Lp ℂ 2 (wmeasX hΩ hq hsurj hne w))
    (hg : MemLp (g : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => w z - γ z))
    (ha : MemLp (a : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => w z + γ z)) :
    ‖⟪g, a⟫_ℂ‖ ≤ (eLpNorm (g : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => w z - γ z)).toReal *
      (eLpNorm (a : X → ℂ) 2 (wmeasX hΩ hq hsurj hne fun z => w z + γ z)).toReal := by
  have hac := muX_ac_wmeasX hΩ hq hsurj hne hw
  have hgm : AEStronglyMeasurable (g : X → ℂ) (muX hΩ hq hsurj hne) :=
    (Lp.aestronglyMeasurable g).mono_ac hac
  have ham : AEStronglyMeasurable (a : X → ℂ) (muX hΩ hq hsurj hne) :=
    (Lp.aestronglyMeasurable a).mono_ac hac
  have hng := eLpNorm_exp_mul hΩ hq hfin hsurj hne hw hγ hgm
  have hna := eLpNorm_exp_mul hΩ hq hfin hsurj hne (r := fun z => -γ z) hw hγ.neg ham
  have ew : (fun z => w z - -γ z) = fun z => w z + γ z := by funext z; ring
  rw [ew] at hna
  set G : X → ℂ := fun y => (Real.exp (γ (q y) / 2) : ℂ) * g y
  set A : X → ℂ := fun y => (Real.exp (-γ (q y) / 2) : ℂ) * a y
  have hG : MemLp G 2 (wmeasX hΩ hq hsurj hne w) := by
    rw [memLp_iff, hng]; exact hg
  have hA : MemLp A 2 (wmeasX hΩ hq hsurj hne w) := by
    rw [memLp_iff, hna]; exact ha
  have hinner : ⟪g, a⟫_ℂ = ⟪hG.toLp G, hA.toLp A⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp, hA.coeFn_toLp] with y h1 h2
    rw [h1, h2]
    have he : (Real.exp (γ (q y) / 2) : ℂ) * (Real.exp (-γ (q y) / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf; simp
    simp only [G, A, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    linear_combination (-(conj (g y) * a y)) * he
  rw [hinner]
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [Lp.norm_toLp, Lp.norm_toLp, hng, hna]

end meas

section forms

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

/-- Test `(0,1)`-forms on `X`. -/
def testFormsX : Submodule ℂ (Fin n → X → ℂ) where
  carrier := {f | ∀ j, NiceX hq (f j)}
  add_mem' hf hg j := NiceX.add hq (hf j) (hg j)
  zero_mem' _ := NiceX.zero hq
  smul_mem' c _ hf j := NiceX.const_mul hq (hf j) c

variable {φ₁ φ₂ : (Fin n → ℂ) → ℝ}

/-- `ϑ₁₂` on test forms on `X`, as a linear map into `L²(X, e^{-φ₁∘q})`. -/
def thetaLX (hφ₁ : ContDiffOn ℝ ∞ φ₁ Ω) (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω) :
    testFormsX hq →ₗ[ℂ] Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₁) where
  toFun f := (memLp_wmeasX_niceX hΩ hq hfin hsurj hne
    (NiceX.theta12X hΩ hq hφ₁ hφ₂ f.2) hφ₁.continuousOn).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun y =>
      theta12X_add hΩ hq hφ₂ (fun j => (f.2 j).1) (fun j => (g.2 j).1) y)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun y =>
      theta12X_smul hΩ hq hφ₂ (fun j => (f.2 j).1) c y)

/-- The inclusion of test forms on `X` into `L²(X, e^{-φ₂∘q})` forms. -/
def iotaLX (hφ₂ : ContinuousOn φ₂ Ω) :
    testFormsX hq →ₗ[ℂ] PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂)) where
  toFun f := WithLp.toLp 2 fun j =>
    (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (f.2 j) hφ₂).toLp (f.1 j)
  map_add' f g := by
    rw [← WithLp.toLp_add]; congr 1
  map_smul' c f := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]; congr 1

lemma iotaLX_apply (hφ₂ : ContinuousOn φ₂ Ω) (f : testFormsX hq) (j : Fin n) :
    (iotaLX hΩ hq hfin hsurj hne hφ₂ f) j =
      (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (f.2 j) hφ₂).toLp (f.1 j) := rfl

/-- The weighted test vector `conj (∂̄ᵢU) e^{φ₂∘q}`. -/
def dbarWX (φ₂ : (Fin n → ℂ) → ℝ) (i : Fin n) (U : X → ℂ) (y : X) : ℂ :=
  conj (dbarX hq i U y) * wtInv φ₂ (q y)

include hΩ in
lemma NiceX.dbarWX (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω) {U : X → ℂ} (hU : NiceX hq U) (i : Fin n) :
    NiceX hq (dbarWX hq φ₂ i U) :=
  NiceX.mul_right hq (NiceX.conj hq (NiceX.dbarX hΩ hq hU i)) (smoothX_wtInv hq hΩ hφ₂)

variable (hφ₂ : ContDiffOn ℝ ∞ φ₂ Ω)

include hφ₂ in
lemma inner_dbarWX {U : X → ℂ} (hU : NiceX hq U) (i : Fin n)
    (F : Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂)) :
    ⟪(memLp_wmeasX_niceX hΩ hq hfin hsurj hne (hU.dbarWX hΩ hq hφ₂ i) hφ₂.continuousOn).toLp _,
      F⟫_ℂ = ∫ z, pushF q (fun y => dbarX hq i U y * F y) z := by
  rw [inner_toLpX hΩ hq hfin hsurj hne hφ₂.continuousOn]
  congr 1; funext z; congr 1; funext y
  have he : (Real.exp (φ₂ (q y)) : ℂ) * (Real.exp (-φ₂ (q y)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  simp only [dbarWX, wtInv, wt, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination (dbarX hq i U y * F y) * he

/-- The vector testing `∫ (a_k ∂̄_jU - a_j ∂̄_kU) = 0` on `X`. -/
def closedVecX {U : X → ℂ} (hU : NiceX hq U) (j k : Fin n) :
    PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂)) :=
  WithLp.toLp 2 (Pi.single k
      ((memLp_wmeasX_niceX hΩ hq hfin hsurj hne (hU.dbarWX hΩ hq hφ₂ j) hφ₂.continuousOn).toLp _) -
    Pi.single j
      ((memLp_wmeasX_niceX hΩ hq hfin hsurj hne (hU.dbarWX hΩ hq hφ₂ k) hφ₂.continuousOn).toLp _))

lemma inner_closedVecX {U : X → ℂ} (hU : NiceX hq U) (j k : Fin n)
    (a : PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂))) :
    ⟪closedVecX hΩ hq hfin hsurj hne hφ₂ hU j k, a⟫_ℂ =
      (∫ z, pushF q (fun y => dbarX hq j U y * (a k : X → ℂ) y) z) -
        ∫ z, pushF q (fun y => dbarX hq k U y * (a j : X → ℂ) y) z := by
  classical
  rw [PiLp.inner_apply]
  simp only [closedVecX, PiLp.toLp_apply, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  rw [inner_single, inner_single, inner_dbarWX hΩ hq hfin hsurj hne hφ₂ hU,
    inner_dbarWX hΩ hq hfin hsurj hne hφ₂ hU]

/-- **Weakly `∂̄`-closed `L²` forms on `X`.** -/
def closedFormsX : Submodule ℂ (PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂))) where
  carrier := {a | ∀ U (hU : NiceX hq U) j k,
    ⟪closedVecX hΩ hq hfin hsurj hne hφ₂ hU j k, a⟫_ℂ = 0}
  add_mem' ha hb U hU j k := by rw [inner_add_right, ha U hU j k, hb U hU j k, add_zero]
  zero_mem' U hU j k := inner_zero_right _
  smul_mem' c a ha U hU j k := by rw [inner_smul_right, ha U hU j k, mul_zero]

lemma isClosed_closedFormsX :
    IsClosed (closedFormsX hΩ hq hfin hsurj hne hφ₂ :
      Set (PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂)))) := by
  have e : (closedFormsX hΩ hq hfin hsurj hne hφ₂ :
      Set (PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂)))) =
      ⋂ U, ⋂ (hU : NiceX hq U), ⋂ j, ⋂ k,
        {a | ⟪closedVecX hΩ hq hfin hsurj hne hφ₂ hU j k, a⟫_ℂ = 0} := by
    ext a; simp [closedFormsX]
  rw [e]
  exact isClosed_iInter fun U => isClosed_iInter fun hU => isClosed_iInter fun j =>
    isClosed_iInter fun k => isClosed_eq (continuous_const.inner continuous_id) continuous_const

lemma hasOrthogonalProjection_closedFormsX :
    (closedFormsX hΩ hq hfin hsurj hne hφ₂).HasOrthogonalProjection :=
  haveI : CompleteSpace (closedFormsX hΩ hq hfin hsurj hne hφ₂) :=
    completeSpace_coe_iff_isComplete.2 (isClosed_closedFormsX hΩ hq hfin hsurj hne hφ₂).isComplete
  inferInstance

/-- **Closed forms on `X` satisfy the unweighted weak equations.** -/
lemma closedFormsX_integral {a : PiLp 2 (fun _ : Fin n => Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₂))}
    (ha : a ∈ closedFormsX hΩ hq hfin hsurj hne hφ₂) (j k : Fin n) (U : X → ℂ)
    (hU : NiceX hq U) :
    ∫ z, pushF q (fun y => (a k : X → ℂ) y * dbarX hq j U y -
      (a j : X → ℂ) y * dbarX hq k U y) z = 0 := by
  have h := ha U hU j k
  rw [inner_closedVecX] at h
  have hI : ∀ i i', Integrable (pushF q fun y => (a i : X → ℂ) y * dbarX hq i' U y) :=
    fun i i' => integrable_pushF_of_muX hΩ hq hfin hsurj hne
      (integrable_wmeasX_mul_niceX hΩ hq hfin hsurj hne hφ₂.continuousOn (Lp.memLp (a i))
        (NiceX.dbarX hΩ hq hU i'))
  have e : ∀ i i', ∫ z, pushF q (fun y => dbarX hq i' U y * (a i : X → ℂ) y) z =
      ∫ z, pushF q (fun y => (a i : X → ℂ) y * dbarX hq i' U y) z := fun i i' => by
    congr 1; funext z; congr 1; funext y; ring
  rw [e, e] at h
  rw [← h, ← integral_sub (hI k j) (hI j k)]
  congr 1; funext z; exact pushF_sub hfin _ _ z

/-- The `∂̄` of a test function on `X`, as a test form. -/
def dbarFormX {u : X → ℂ} (hu : NiceX hq u) : testFormsX hq :=
  ⟨fun j => dbarX hq j u, fun j => NiceX.dbarX hΩ hq hu j⟩

include hφ₂ in
/-- **`∂̄` of a test function is weakly closed.** -/
lemma iotaLX_dbar_mem {u : X → ℂ} (hu : NiceX hq u) :
    iotaLX hΩ hq hfin hsurj hne hφ₂.continuousOn (dbarFormX hΩ hq hu) ∈
      closedFormsX hΩ hq hfin hsurj hne hφ₂ := by
  intro U hU j k
  rw [inner_closedVecX, iotaLX_apply, iotaLX_apply]
  have e : ∀ i i', ∫ z, pushF q (fun y => dbarX hq i U y *
      ((memLp_wmeasX_niceX hΩ hq hfin hsurj hne ((dbarFormX hΩ hq hu).2 i') hφ₂.continuousOn).toLp
        ((dbarFormX hΩ hq hu).1 i') : X → ℂ) y) z =
      ∫ z, pushF q (fun y => dbarX hq i U y * dbarX hq i' u y) z := fun i i' =>
    integral_pushF_congr_wmeasX hΩ hq hfin hsurj hne hφ₂.continuousOn (MemLp.coeFn_toLp _)
  rw [e, e]
  rw [integral_pushF_mul_dbarX hΩ hq hfin hsurj (hU.1.dbarX hΩ hq j) hu.1 (Or.inr hu.2) k,
    integral_pushF_mul_dbarX hΩ hq hfin hsurj (hU.1.dbarX hΩ hq k) hu.1 (Or.inr hu.2) j]
  have hc : ∀ y, dbarX hq k (dbarX hq j U) y = dbarX hq j (dbarX hq k U) y := fun y =>
    dbarX_comm hΩ hq hU.1 k j y
  simp_rw [hc]
  ring

end forms

end RDom

end StableAdams.EtaleHomotopyType

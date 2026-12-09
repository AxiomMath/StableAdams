module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.MorreyKohnHormander
public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.FormalAdjoint
public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint

@[expose] public section

/-!
# The twisted a priori estimate on `X`, with a variable positivity function

* Real fibre sums: `pushF_ofReal`, `pushF_mono`, `continuous_pushF`, `integrable_pushF_of_continuous`.
* `thetaX_eq`, `theta12X_eq`: the operators on `X` are the `ℂⁿ` operators applied to lifts.
* **`twisted_estimate_X`**: for test forms on `X`, with `φ, ψ` smooth on `Ω`, `c ≥ 0` and
  `Re ∑ φ_{jk̄} t_j t̄_k ≥ (2|∂ψ|² + c e^{ψ})|t|²` on `Ω`,

    `∫ p_*(c |f|² e^{-(φ-ψ)}) ≤ 2 ∫ p_*(|ϑ₁₂ f|² e^{-(φ-2ψ)}) + ½ ∑_{j,k} ∫ p_*(|∂̄ⱼfₖ - ∂̄ₖfⱼ|² e^{-φ})`.

  This is Hörmander's estimate (*An introduction to complex analysis in several variables*,
  §4.2 and Lemma 4.4.1) on the Riemann domain `X`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  (hsurj : Surjective q)

section real

include hfin in
lemma pushF_ofReal (F : X → ℝ) (z : Fin n → ℂ) :
    pushF q (fun x => (F x : ℂ)) z = ((pushF q F z : ℝ) : ℂ) := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), Complex.ofReal_sum]

include hfin in
lemma re_pushF (F : X → ℂ) (z : Fin n → ℂ) :
    (pushF q F z).re = pushF q (fun x => (F x).re) z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), Complex.re_sum]

include hfin in
lemma pushF_mono {F G : X → ℝ} (h : ∀ x, F x ≤ G x) (z : Fin n → ℂ) :
    pushF q F z ≤ pushF q G z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z)]
  exact Finset.sum_le_sum fun x _ => h x

include hfin in
lemma pushF_nonneg {F : X → ℝ} (h : ∀ x, 0 ≤ F x) (z : Fin n → ℂ) : 0 ≤ pushF q F z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z)]
  exact Finset.sum_nonneg fun x _ => h x

lemma pushF_eq_zero_of_notMem' {E : Type*} [AddCommMonoid E] {F : X → E} {z : Fin n → ℂ}
    (hz : z ∉ (fun x => (q x : Fin n → ℂ)) '' tsupport F) : pushF q F z = 0 :=
  pushF_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun h => hz ⟨x, h, hx⟩

include hΩ hq hfin in
/-- **Fibre sums of continuous compactly supported functions are continuous.** -/
lemma continuous_pushF {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    {F : X → E} (hF : Continuous F) (hc : HasCompactSupport F) : Continuous (pushF q F) := by
  classical
  have hK : IsCompact ((fun x => (q x : Fin n → ℂ)) '' tsupport F) :=
    hc.image (continuous_subtype_val.comp hq.continuous)
  have hKΩ : (fun x => (q x : Fin n → ℂ)) '' tsupport F ⊆ Ω := by
    rintro _ ⟨x, -, rfl⟩; exact (q x).2
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ (fun x => (q x : Fin n → ℂ)) '' tsupport F
  · obtain ⟨x₀, -, rfl⟩ := hz
    have hl : (fun z => ∑ x ∈ (hfin (q x₀)).toFinset, F (sec hq x z)) =ᶠ[𝓝 (q x₀ : Fin n → ℂ)]
        pushF q F := (pushF_local hΩ hq hfin F x₀).mono fun z hz => hz.symm
    refine ContinuousAt.congr ?_ hl
    refine tendsto_finsetSum _ fun x hx => ?_
    have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
    have hc' := continuousAt_sec hΩ hq x
    rw [hx'] at hc'
    exact hF.continuousAt.comp hc'
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact (pushF_eq_zero_of_notMem' hy).symm

include hq in
lemma hasCompactSupport_pushF {E : Type*} [AddCommMonoid E] {F : X → E}
    (hc : HasCompactSupport F) : HasCompactSupport (pushF q F) :=
  HasCompactSupport.intro (hc.image (continuous_subtype_val.comp hq.continuous))
    fun _ hz => pushF_eq_zero_of_notMem' hz

include hΩ hq hfin in
lemma integrable_pushF_of_continuous {F : X → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable (pushF q F) :=
  (continuous_pushF hΩ hq hfin hF hc).integrable_of_hasCompactSupport (hasCompactSupport_pushF hq hc)

end real

/-- `ϑ₁₂` on `X`. -/
def theta12X (φ₁ φ₂ : (Fin n → ℂ) → ℝ) (f : Fin n → X → ℂ) (x : X) : ℂ :=
  -(wtInv φ₁ (q x) * ∑ j, dzX hq j (fun y => wt φ₂ (q y) * f j y) x)

/-- The lifted form at `x`. -/
def lf (f : Fin n → X → ℂ) (x : X) : Fin n → (Fin n → ℂ) → ℂ := fun j => lift hq (f j) x

lemma lf_self (f : Fin n → X → ℂ) (x : X) (j : Fin n) : lf hq f x j (q x) = f j x := by
  simp only [lf, lift, sec_self]

lemma thetaX_eq (φ : (Fin n → ℂ) → ℝ) (f : Fin n → X → ℂ) (x : X) :
    thetaX hq φ f x = theta φ (lf hq f x) (q x) := by
  simp only [thetaX, theta, deltaX, deltaJ, lf_self]
  rfl

include hΩ in
lemma theta12X_eq (φ₁ φ₂ : (Fin n → ℂ) → ℝ) (f : Fin n → X → ℂ) (x : X) :
    theta12X hq φ₁ φ₂ f x = theta12 φ₁ φ₂ (lf hq f x) (q x) := by
  simp only [theta12X, theta12]
  refine congrArg (fun S => -(wtInv φ₁ (q x) * S)) ?_
  refine Finset.sum_congr rfl fun j _ => dzJ_congr j ?_
  filter_upwards [q_sec_eventually hΩ hq x] with z hz
  simp only [lift, lf, hz]

include hΩ in
lemma SmoothX.continuous {F : X → ℂ} (hF : SmoothX hq F) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have h1 : (fun y => lift hq F x (q y : Fin n → ℂ)) =ᶠ[𝓝 x] F := by
    filter_upwards [sec_apply_eventually hq x] with y hy
    simp only [lift, hy.2]
  refine ContinuousAt.congr ?_ h1
  have hc : ContinuousAt (lift hq F x) (q x : Fin n → ℂ) := (hF x).continuousAt
  exact hc.comp (f := fun y => (q y : Fin n → ℂ))
    (continuous_subtype_val.comp hq.continuous).continuousAt

lemma continuous_comp_q {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω)
    (hqc : Continuous q) : Continuous fun x => w (q x : Fin n → ℂ) :=
  hw.comp_continuous (continuous_subtype_val.comp hqc) fun x => (q x).2

include hΩ hfin in
lemma integrable_normsq {G : X → ℂ} (hG : NiceX hq G) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) :
    Integrable (pushF q fun x => ‖G x‖ ^ 2 * Real.exp (-w (q x))) := by
  refine integrable_pushF_of_continuous hΩ hq hfin
    (((hG.1.continuous hΩ hq).norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_comp_q hw hq.continuous).neg)) ?_
  exact (hG.2.comp_left (g := fun v : ℂ => ‖v‖ ^ 2) (by simp)).mul_right

variable {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)

include hΩ hfin hsurj hφ in
lemma re_ipX_self {a : X → ℂ} (ha : NiceX hq a) :
    (ipX q φ a a).re = ∫ z, pushF q (fun x => ‖a x‖ ^ 2 * Real.exp (-φ (q x))) z := by
  have e : (fun x => a x * conj (a x) * wt φ (q x)) =
      fun x => ((‖a x‖ ^ 2 * Real.exp (-φ (q x)) : ℝ) : ℂ) := by
    funext x
    rw [Complex.mul_conj, wt, Complex.normSq_eq_norm_sq]
    push_cast; ring
  simp only [ipX, e, pushF_ofReal hfin]
  rw [integral_complex_ofReal]
  rfl

include hΩ hfin hsurj hφ in
lemma re_hess_sum_X {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    (∑ j, ∑ k, ∫ z, pushF q
        (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z).re =
      ∫ z, pushF q (fun x => (∑ j, ∑ k, hessC φ j k (q x) * f j x * conj (f k x)).re *
        Real.exp (-φ (q x))) z := by
  have hn : ∀ j k, NiceX hq fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x) :=
    fun j k => NiceX.mul_right hq (NiceX.mul_right hq (NiceX.mul_left hq
      (smoothX_hessC hΩ hq hφ j k) (hf j)) ((hf k).1.conj hq)) (smoothX_wt hΩ hq hφ)
  have hint := fun j k => integrable_pushF hΩ hq hfin hsurj (hn j k)
  have e1 : ∑ j, ∑ k, ∫ z, pushF q
      (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z =
      ∫ z, pushF q (fun x => ∑ j, ∑ k,
        hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z := by
    have e0 : (fun z => pushF q (fun x => ∑ j, ∑ k,
        hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z) =
        fun z => ∑ j, ∑ k, pushF q
          (fun x => hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) z := by
      funext z
      rw [pushF_sum hfin]
      exact Finset.sum_congr rfl fun j _ => pushF_sum hfin _ _ _
    rw [e0, integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => hint j k]
    exact Finset.sum_congr rfl fun j _ => (integral_finsetSum Finset.univ fun k _ => hint j k).symm
  have hi : Integrable (pushF q fun x => ∑ j, ∑ k,
      hessC φ j k (q x) * f j x * conj (f k x) * wt φ (q x)) :=
    integrable_pushF hΩ hq hfin hsurj (NiceX.sum hq _ fun j => NiceX.sum hq _ fun k => hn j k)
  have hre := integral_re hi
  simp only [RCLike.re_to_complex] at hre
  rw [e1, ← hre]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [re_pushF hfin]
  congr 1; funext x
  simp_rw [← Finset.sum_mul]
  rw [wt, Complex.re_mul_ofReal]

set_option maxHeartbeats 1600000 in
include hΩ hfin hsurj hφ in
/-- **The Morrey–Kohn–Hörmander identity on `X`, real form.** -/
lemma mkh_real_X {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    (∫ z, pushF q (fun x => ‖thetaX hq φ f x‖ ^ 2 * Real.exp (-φ (q x))) z) +
        (1 / 2) * ∑ j, ∑ k, (∫ z, pushF q (fun x =>
          ‖dbarX hq j (f k) x - dbarX hq k (f j) x‖ ^ 2 * Real.exp (-φ (q x))) z) =
      (∫ z, pushF q (fun x => (∑ j, ∑ k, hessC φ j k (q x) * f j x * conj (f k x)).re *
          Real.exp (-φ (q x))) z) +
        ∑ j, ∑ k, (∫ z, pushF q (fun x => ‖dbarX hq k (f j) x‖ ^ 2 *
          Real.exp (-φ (q x))) z) := by
  have M := congrArg Complex.re (mkh_identity_X hΩ hq hfin hsurj hφ hf)
  have hD : ∀ j k, NiceX hq fun x => dbarX hq j (f k) x - dbarX hq k (f j) x := fun j k =>
    ((hf k).dbarX hΩ hq j).sub hq ((hf j).dbarX hΩ hq k)
  have hT : NiceX hq (thetaX hq φ f) :=
    (NiceX.sum hq _ fun j => (hf j).deltaX hΩ hq hφ j).neg hq
  have A1 := re_ipX_self hΩ hq hfin hsurj hφ hT
  have A2 : ((1 / 2 : ℂ) * ∑ j, ∑ k,
      ipX q φ (fun x => dbarX hq j (f k) x - dbarX hq k (f j) x)
        (fun x => dbarX hq j (f k) x - dbarX hq k (f j) x)).re =
      (1 / 2) * ∑ j, ∑ k, (∫ z, pushF q (fun x =>
        ‖dbarX hq j (f k) x - dbarX hq k (f j) x‖ ^ 2 * Real.exp (-φ (q x))) z) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => re_ipX_self hΩ hq hfin hsurj hφ (hD j k)
  have A4 : (∑ j, ∑ k, ipX q φ (dbarX hq k (f j)) (dbarX hq k (f j))).re =
      ∑ j, ∑ k, (∫ z, pushF q (fun x => ‖dbarX hq k (f j) x‖ ^ 2 *
        Real.exp (-φ (q x))) z) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => re_ipX_self hΩ hq hfin hsurj hφ ((hf j).dbarX hΩ hq k)
  rw [Complex.add_re, Complex.add_re, A1, A2, re_hess_sum_X hΩ hq hfin hsurj hφ hf, A4] at M
  exact M

include hfin in
lemma pushF_const_mul_real (c : ℝ) (F : X → ℝ) (z : Fin n → ℂ) :
    pushF q (fun x => c * F x) z = c * pushF q F z := by
  simp only [pushF]
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z),
    finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z), Finset.mul_sum]

include hfin in
lemma pushF_sub_real (F G : X → ℝ) (z : Fin n → ℂ) :
    pushF q (fun x => F x - G x) z = pushF q F z - pushF q G z :=
  finsum_mem_sub_distrib F G (finite_fib hfin z)

variable {ψ : (Fin n → ℂ) → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω)

set_option maxHeartbeats 3200000 in
include hΩ hfin hsurj hφ hψ in
/-- **The twisted a priori estimate on `X`**, with a variable positivity function `c`. -/
theorem twisted_estimate_X {c : (Fin n → ℂ) → ℝ} (hc0 : ∀ z, 0 ≤ c z)
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 + c z * Real.exp (ψ z)) *
      ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
    {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    ∫ z, pushF q (fun x => c (q x) * (∑ j, ‖f j x‖ ^ 2) * Real.exp (-(φ (q x) - ψ (q x)))) z ≤
      2 * (∫ z, pushF q (fun x => ‖theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f x‖ ^ 2 *
          Real.exp (-(φ (q x) - 2 * ψ (q x)))) z) +
        (1 / 2) * ∑ j, ∑ k, (∫ z, pushF q (fun x =>
          ‖dbarX hq j (f k) x - dbarX hq k (f j) x‖ ^ 2 * Real.exp (-φ (q x))) z) := by
  classical
  have hφ₁ : ContinuousOn (fun w => φ w - 2 * ψ w) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have hqc := hq.continuous
  have hfc : ∀ j, Continuous (f j) := fun j => (hf j).1.continuous hΩ hq
  have hexpc : Continuous fun x => Real.exp (-φ (q x)) :=
    Real.continuous_exp.comp (continuous_comp_q hφ.continuousOn hqc).neg
  have hfK : HasCompactSupport fun x => ∑ j, ‖f j x‖ ^ 2 := by
    have := (NiceX.sum hq Finset.univ fun j => NiceX.mul_right hq (hf j) ((hf j).1.conj hq)).2
    refine this.mono fun x hx h => hx ?_
    have h' : ∑ j, f j x * conj (f j x) = 0 := h
    have : ((∑ j, ‖f j x‖ ^ 2 : ℝ) : ℂ) = ∑ j, f j x * conj (f j x) := by
      push_cast; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    exact_mod_cast this.trans h'
  have M := mkh_real_X hΩ hq hfin hsurj hφ hf
  -- the comparison term `B`
  have hdψ : ∀ j, Continuous fun x => ‖dzJ j (phC ψ) (q x : Fin n → ℂ)‖ :=
    fun j => ((smoothX_dzJ_phC hΩ hq hψ j).continuous hΩ hq).norm
  have hPc : Continuous fun x => 2 * ((∑ j, ‖dzJ j (phC ψ) (q x : Fin n → ℂ)‖ ^ 2) *
      ∑ j, ‖f j x‖ ^ 2) * Real.exp (-φ (q x)) :=
    (continuous_const.mul ((continuous_finsetSum _ fun j _ => (hdψ j).pow 2).mul
      (continuous_finsetSum _ fun j _ => (hfc j).norm.pow 2))).mul hexpc
  have hPi : Integrable (pushF q fun x => 2 * ((∑ j, ‖dzJ j (phC ψ) (q x : Fin n → ℂ)‖ ^ 2) *
      ∑ j, ‖f j x‖ ^ 2) * Real.exp (-φ (q x))) :=
    integrable_pushF_of_continuous hΩ hq hfin hPc (hfK.mul_left.mul_left.mul_right)
  -- the Hessian term `A`
  have hHc : Continuous fun x => (∑ j, ∑ k, hessC φ j k (q x) * f j x * conj (f k x)).re *
      Real.exp (-φ (q x)) := by
    refine (Complex.continuous_re.comp (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ?_)).mul hexpc
    exact (((smoothX_hessC hΩ hq hφ j k).continuous hΩ hq).mul (hfc j)).mul
      (Complex.continuous_conj.comp (hfc k))
  have hHK : HasCompactSupport fun x => (∑ j, ∑ k, hessC φ j k (q x) * f j x * conj (f k x)).re *
      Real.exp (-φ (q x)) := by
    refine HasCompactSupport.mul_right ?_
    refine hfK.mono fun x hx h => hx ?_
    have h0 : ∀ j, f j x = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖f j x‖).1 h j
        (Finset.mem_univ j)
      simpa using this
    simp [h0]
  have hHi := integrable_pushF_of_continuous hΩ hq hfin hHc hHK
  -- the `ϑ` terms
  have hθN : NiceX hq (thetaX hq φ f) :=
    (NiceX.sum hq _ fun j => (hf j).deltaX hΩ hq hφ j).neg hq
  have hθi := integrable_normsq hΩ hq hfin hθN hφ.continuousOn
  have hθ12N : NiceX hq (theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f) := by
    refine NiceX.neg hq (NiceX.mul_left hq ?_ (NiceX.sum hq _ fun j => ?_))
    · exact smoothX_pullback hΩ hq (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiff_exp.comp_contDiffOn (hφ.sub (contDiffOn_const.mul hψ))))
    · exact NiceX.dzX hΩ hq (NiceX.mul_left hq (smoothX_wt hΩ hq (hφ.sub hψ)) (hf j)) j
  have hTi := integrable_normsq hΩ hq hfin hθ12N hφ₁
  -- the pointwise bound for `ϑ`
  have hθbound : ∫ z, pushF q (fun x => ‖thetaX hq φ f x‖ ^ 2 * Real.exp (-φ (q x))) z ≤
      2 * (∫ z, pushF q (fun x => ‖theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f x‖ ^ 2 *
          Real.exp (-(φ (q x) - 2 * ψ (q x)))) z) +
        ∫ z, pushF q (fun x => 2 * ((∑ j, ‖dzJ j (phC ψ) (q x : Fin n → ℂ)‖ ^ 2) *
          ∑ j, ‖f j x‖ ^ 2) * Real.exp (-φ (q x))) z := by
    rw [← integral_const_mul, ← integral_add (hTi.const_mul 2) hPi]
    refine integral_mono hθi ((hTi.const_mul 2).add hPi) fun z => ?_
    rw [← pushF_const_mul_real hfin, ← pushF_add hfin]
    refine pushF_mono hfin (fun x => ?_) z
    have hzΩ := hΩ.mem_nhds (q x).2
    have hφd := (hφ.differentiableOn (by simp)).differentiableAt hzΩ
    have hψd := (hψ.differentiableOn (by simp)).differentiableAt hzΩ
    have hb := norm_theta_sq_le hφd hψd (f := lf hq f x)
      (fun j => ((hf j).1 x).differentiableAt (by simp))
    rw [← thetaX_eq, ← theta12X_eq hΩ] at hb
    simp only [lf_self] at hb
    have he : Real.exp (ψ (q x)) ^ 2 * Real.exp (-φ (q x)) =
        Real.exp (-(φ (q x) - 2 * ψ (q x))) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have hE := (Real.exp_pos (-φ (q x))).le
    rw [Pi.add_apply]
    rw [← he]
    nlinarith [mul_le_mul_of_nonneg_right hb hE]
  -- positivity
  have hL : ∫ z, pushF q (fun x => c (q x) * (∑ j, ‖f j x‖ ^ 2) *
        Real.exp (-(φ (q x) - ψ (q x)))) z ≤
      (∫ z, pushF q (fun x => (∑ j, ∑ k, hessC φ j k (q x) * f j x * conj (f k x)).re *
        Real.exp (-φ (q x))) z) -
      ∫ z, pushF q (fun x => 2 * ((∑ j, ‖dzJ j (phC ψ) (q x : Fin n → ℂ)‖ ^ 2) *
          ∑ j, ‖f j x‖ ^ 2) * Real.exp (-φ (q x))) z := by
    rw [← integral_sub hHi hPi]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
      pushF_nonneg hfin (fun x => mul_nonneg (mul_nonneg (hc0 _)
        (Finset.sum_nonneg fun j _ => sq_nonneg _)) (Real.exp_pos _).le) z) (hHi.sub hPi)
      (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← pushF_sub_real hfin]
    refine pushF_mono hfin (fun x => ?_) z
    have hp := hpos _ (q x).2 (fun j => f j x)
    have he : Real.exp (-(φ (q x) - ψ (q x))) = Real.exp (ψ (q x)) * Real.exp (-φ (q x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have hE := (Real.exp_pos (-φ (q x))).le
    nlinarith [mul_le_mul_of_nonneg_right hp hE]
  have hsq_nonneg : 0 ≤ ∑ j, ∑ k, ∫ z, pushF q (fun x => ‖dbarX hq k (f j) x‖ ^ 2 *
      Real.exp (-φ (q x))) z :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      integral_nonneg fun z => pushF_nonneg hfin (fun x => by positivity) z
  linarith

end RDom

end StableAdams.EtaleHomotopyType

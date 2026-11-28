module

public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.ConvexPrescribedSlope
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.CompactlySupportedSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LeviFormComp
import StableAdams.Topology.Covering.CompactPreimage
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# Level weights for Hörmander's exhaustion argument

Let `s` be a smooth exhaustion of `Ω` with compact sublevel sets. At level `k`:

* `etaK s q k m = 1 - smoothTransition (s∘q - (k + 2 + m))` are cutoffs on `X`, equal to `1` on
  `{s∘q ≤ k + 2 + m}`;
* `psiK s k = smoothTransition (s - (k+1)) · log (1 + B² |∇s|²)` dominates their gradients and
  vanishes on `{s ≤ k + 1}`;
* `exists_level`: there is a convex `χ = chiC c k`, zero on `(-∞, k]`, such that `φ₀ + χ ∘ s` and
  `psiK s k` satisfy Hörmander's positivity `(2|∂ψ|² + e^{-γ} e^{ψ}) |t|² ≤ Re ∑ φ_{jl̄} tⱼ t̄ₗ`,
  provided `φ₀_{jl̄} ≥ e^{-γ}` and `s_{jl̄} ≥ ε > 0`.
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

/-- A bound for `|smoothTransition'|`. -/
def bdST : ℝ := exists_bound_deriv_smoothTransition.choose

lemma abs_deriv_smoothTransition_le (x : ℝ) : |deriv smoothTransition x| ≤ bdST :=
  exists_bound_deriv_smoothTransition.choose_spec.2 x

/-- `|∂s|² + |∂̄s|²`. -/
def gradS (s : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  ∑ j, ‖dzJ j (phC s) z‖ ^ 2 + ∑ j, ‖SCV.dbarJ j (phC s) z‖ ^ 2

/-- The level weight `ψ_k`. -/
def psiK (s : (Fin n → ℂ) → ℝ) (k : ℕ) (z : Fin n → ℂ) : ℝ :=
  smoothTransition (s z - (k + 1)) * Real.log (1 + bdST ^ 2 * gradS s z)

lemma gradS_nonneg (s : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : 0 ≤ gradS s z := by
  unfold gradS; positivity

lemma one_add_pos (s : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : 0 < 1 + bdST ^ 2 * gradS s z := by
  have := mul_nonneg (sq_nonneg bdST) (gradS_nonneg s z); linarith

lemma psiK_of_le {s : (Fin n → ℂ) → ℝ} {k : ℕ} {z : Fin n → ℂ} (h : s z ≤ k + 1) :
    psiK s k z = 0 := by
  simp [psiK, smoothTransition.zero_of_nonpos (by linarith : s z - (k + 1) ≤ 0)]

lemma psiK_of_ge {s : (Fin n → ℂ) → ℝ} {k : ℕ} {z : Fin n → ℂ} (h : (k : ℝ) + 2 ≤ s z) :
    psiK s k z = Real.log (1 + bdST ^ 2 * gradS s z) := by
  simp [psiK, smoothTransition.one_of_one_le (by linarith : 1 ≤ s z - (k + 1))]

variable {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {s : (Fin n → ℂ) → ℝ} (hs : ContDiffOn ℝ ∞ s Ω)

include hΩ hs in
lemma contDiffOn_gradS : ContDiffOn ℝ ∞ (gradS s) Ω := by
  have hC : ContDiffOn ℝ ∞ (phC s) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  refine ContDiffOn.add (ContDiffOn.sum fun j _ => ?_) (ContDiffOn.sum fun j _ => ?_)
  · exact (contDiff_norm_sq ℝ).comp_contDiffOn (contDiffOn_dzJ' hΩ hC j)
  · exact (contDiff_norm_sq ℝ).comp_contDiffOn (contDiffOn_dbarJ hΩ hC j)

include hΩ hs in
lemma contDiffOn_psiK (k : ℕ) : ContDiffOn ℝ ∞ (psiK s k) Ω := by
  refine (smoothTransition.contDiff.comp_contDiffOn (hs.sub contDiffOn_const)).mul ?_
  exact ContDiffOn.log (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_gradS hΩ hs)))
    fun z _ => (one_add_pos s z).ne'

include hΩ hs in
lemma dzJ_psiK_of_lt {k : ℕ} {z : Fin n → ℂ} (hz : z ∈ Ω) (h : s z < k + 1) (j : Fin n) :
    dzJ j (phC (psiK s k)) z = 0 := by
  have hO : IsOpen (Ω ∩ s ⁻¹' Iio ((k : ℝ) + 1)) :=
    hs.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
  have he : phC (psiK s k) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hO.mem_nhds ⟨hz, h⟩] with w hw
    simp [phC, psiK_of_le (le_of_lt hw.2)]
  rw [dzJ_congr j he]; simp [dzJ]

/-- The excess `2|∂ψ_k|² + e^{-γ}(e^{ψ_k} - 1)`. -/
def RK (s γ : (Fin n → ℂ) → ℝ) (k : ℕ) (z : Fin n → ℂ) : ℝ :=
  2 * ∑ j, ‖dzJ j (phC (psiK s k)) z‖ ^ 2 + Real.exp (-γ z) * (Real.exp (psiK s k z) - 1)

include hΩ hs in
lemma continuousOn_RK {γ : (Fin n → ℂ) → ℝ} (hγ : ContinuousOn γ Ω) (k : ℕ) :
    ContinuousOn (RK s γ k) Ω := by
  have hψ := contDiffOn_psiK hΩ hs k
  have hψC : ContDiffOn ℝ ∞ (phC (psiK s k)) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn hψ
  have hsum : ContinuousOn (fun z => ∑ j, ‖dzJ j (phC (psiK s k)) z‖ ^ 2) Ω :=
    continuousOn_finsetSum _ fun j _ => (continuous_norm.comp_continuousOn
      (contDiffOn_dzJ' hΩ hψC j).continuousOn).pow 2
  have hexp : ContinuousOn (fun z => Real.exp (-γ z) * (Real.exp (psiK s k z) - 1)) Ω :=
    (Real.continuous_exp.comp_continuousOn hγ.neg).mul
      ((Real.continuous_exp.comp_continuousOn hψ.continuousOn).sub continuousOn_const)
  exact (continuousOn_const.mul hsum).add hexp

variable {φ₀ γ ε : (Fin n → ℂ) → ℝ}

set_option maxHeartbeats 1600000 in
include hΩ hs in
/-- **Positivity at level `k`.** -/
theorem exists_level (hsK : ∀ t : ℝ, IsCompact {z | z ∈ Ω ∧ s z ≤ t})
    (hε : ContinuousOn ε Ω) (hεpos : ∀ z ∈ Ω, 0 < ε z)
    (hlev : ∀ z ∈ Ω, ∀ t : Fin n → ℂ,
      ε z * ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ l, hessC s j l z * t j * conj (t l)).re)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ Ω) (hγ : ContinuousOn γ Ω)
    (hpos₀ : ∀ z ∈ Ω, ∀ t : Fin n → ℂ,
      Real.exp (-γ z) * ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ l, hessC φ₀ j l z * t j * conj (t l)).re)
    (k : ℕ) :
    ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ z ∈ Ω, ∀ t : Fin n → ℂ,
      (2 * ∑ j, ‖dzJ j (phC (psiK s k)) z‖ ^ 2 +
        Real.exp (-γ z) * Real.exp (psiK s k z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ l, hessC (fun w => φ₀ w + chiC c k (s w)) j l z * t j * conj (t l)).re := by
  classical
  have hR := continuousOn_RK hΩ hs hγ k
  have hRε : ContinuousOn (fun z => RK s γ k z / ε z) Ω :=
    hR.div hε fun z hz => (hεpos z hz).ne'
  have hb : ∀ j : ℕ, ∃ C, ∀ z ∈ {z | z ∈ Ω ∧ s z ≤ (k : ℝ) + j + 2}, ‖RK s γ k z / ε z‖ ≤ C :=
    fun j => (hsK _).exists_bound_of_continuousOn (hRε.mono fun z hz => hz.1)
  choose C hC using hb
  set c : ℕ → ℝ := fun j => max (C j) 0
  have hc0 : ∀ j, 0 ≤ c j := fun j => le_max_right _ _
  refine ⟨c, hc0, fun z hz t => ?_⟩
  have hχ := contDiff_chiC c k
  have hg : ContDiffOn ℝ ∞ (fun w => chiC c k (s w)) Ω := hχ.comp_contDiffOn hs
  have hsum : (∑ j, ∑ l, hessC (fun w => φ₀ w + chiC c k (s w)) j l z * t j * conj (t l)).re =
      (∑ j, ∑ l, hessC φ₀ j l z * t j * conj (t l)).re +
        (∑ j, ∑ l, hessC (fun w => chiC c k (s w)) j l z * t j * conj (t l)).re := by
    rw [← Complex.add_re]
    congr 1
    simp_rw [hessC_add hΩ hφ₀ hg hz, add_mul, Finset.sum_add_distrib]
  have h1 := hpos₀ z hz t
  have h2 := re_levi_comp_ge hΩ hχ (deriv2_chiC_nonneg hc0 k) hs hz t
  have h3 := hlev z hz t
  have hd0 := deriv_chiC_nonneg hc0 (k : ℝ) (s z)
  have hT : 0 ≤ ∑ j, ‖t j‖ ^ 2 := by positivity
  -- the key inequality `RK ≤ χ'(s) ε`
  have key : RK s γ k z ≤ deriv (chiC c k) (s z) * ε z := by
    by_cases hlt : s z < k + 1
    · have h0 : RK s γ k z = 0 := by
        simp only [RK, dzJ_psiK_of_lt hΩ hs hz hlt, norm_zero, psiK_of_le hlt.le]
        simp
      rw [h0]; exact mul_nonneg hd0 (hεpos z hz).le
    · rw [not_lt] at hlt
      set j := ⌊s z - k - 1⌋₊
      have hj1 : (j : ℝ) ≤ s z - k - 1 := Nat.floor_le (by linarith)
      have hj2 : s z - k - 1 < j + 1 := Nat.lt_floor_add_one _
      have hzK : z ∈ {z | z ∈ Ω ∧ s z ≤ (k : ℝ) + j + 2} := ⟨hz, by linarith⟩
      have hcj : RK s γ k z / ε z ≤ c j :=
        (le_abs_self _).trans ((hC j z hzK).trans (le_max_left _ _))
      have hχj : c j ≤ deriv (chiC c k) (s z) := le_deriv_chiC hc0 (k : ℝ) (by linarith)
      have hεz := hεpos z hz
      calc RK s γ k z = RK s γ k z / ε z * ε z := by field_simp
        _ ≤ deriv (chiC c k) (s z) * ε z :=
          mul_le_mul_of_nonneg_right (hcj.trans hχj) hεz.le
  have hRdef : 2 * ∑ j, ‖dzJ j (phC (psiK s k)) z‖ ^ 2 + Real.exp (-γ z) * Real.exp (psiK s k z) =
      RK s γ k z + Real.exp (-γ z) := by
    simp only [RK]; ring
  rw [hsum, hRdef]
  have h4 : deriv (chiC c k) (s z) * (ε z * ∑ j, ‖t j‖ ^ 2) ≤
      deriv (chiC c k) (s z) * (∑ j, ∑ l, hessC s j l z * t j * conj (t l)).re :=
    mul_le_mul_of_nonneg_left h3 hd0
  nlinarith [mul_le_mul_of_nonneg_right key hT]

section cut

variable {X : Type*} [TopologicalSpace X] [T2Space X] {q : X → Ω} (hq : IsCoveringMap q)
  (hfin : ∀ w, (q ⁻¹' {w}).Finite)

/-- The cutoffs at level `k`. -/
def etaK (s : (Fin n → ℂ) → ℝ) (q : X → Ω) (k m : ℕ) (y : X) : ℂ :=
  ((1 - smoothTransition (s (q y) - (k + 2 + m)) : ℝ) : ℂ)

lemma hasDerivAt_cutF (a t : ℝ) :
    HasDerivAt (fun t => 1 - smoothTransition (t - a)) (-deriv smoothTransition (t - a)) t :=
  (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp_sub_const
    t a).const_sub 1

include hΩ hs in
lemma dzX_etaK_eq (k m : ℕ) (j : Fin n) (y : X) :
    dzX hq j (etaK s q k m) y =
      ((-deriv smoothTransition (s (q y) - (k + 2 + m)) : ℝ) : ℂ) * dzJ j (phC s) (q y) := by
  have hsd : DifferentiableAt ℝ s (q y) :=
    (hs.contDiffAt (hΩ.mem_nhds (q y).2)).differentiableAt (by simp)
  have e : etaK s q k m = fun y' => phC (fun z => 1 - smoothTransition (s z - (k + 2 + m)))
      (q y') := rfl
  rw [e, dzX_pullback hΩ hq, dzJ_phC_comp (hasDerivAt_cutF _ _).differentiableAt hsd,
    (hasDerivAt_cutF _ _).deriv]

include hΩ hs in
lemma dbarX_etaK_eq (k m : ℕ) (j : Fin n) (y : X) :
    dbarX hq j (etaK s q k m) y =
      ((-deriv smoothTransition (s (q y) - (k + 2 + m)) : ℝ) : ℂ) * SCV.dbarJ j (phC s) (q y) := by
  have hsd : DifferentiableAt ℝ s (q y) :=
    (hs.contDiffAt (hΩ.mem_nhds (q y).2)).differentiableAt (by simp)
  have e : etaK s q k m = fun y' => phC (fun z => 1 - smoothTransition (s z - (k + 2 + m)))
      (q y') := rfl
  rw [e, dbarX_pullback hΩ hq, dbarJ_phC_comp (hasDerivAt_cutF _ _).differentiableAt hsd,
    (hasDerivAt_cutF _ _).deriv]

/-- The gradient bound behind the cutoff estimates. -/
lemma sq_deriv_mul_le_exp_psiK {k m : ℕ} {z : Fin n → ℂ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ gradS s z) :
    (deriv smoothTransition (s z - (k + 2 + m))) ^ 2 * A ≤ Real.exp (psiK s k z) := by
  by_cases h0 : s z - (k + 2 + m) ≤ 0
  · rw [deriv_smoothTransition_of_nonpos h0]; simp [Real.exp_pos]; positivity
  · rw [not_le] at h0
    have hge : (k : ℝ) + 2 ≤ s z := by
      have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    rw [psiK_of_ge hge, Real.exp_log (one_add_pos s z)]
    have hd : (deriv smoothTransition (s z - (k + 2 + m))) ^ 2 ≤ bdST ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le _) 2
    have := mul_le_mul hd hA hA0 (sq_nonneg _)
    nlinarith [sq_nonneg bdST]

include hΩ hs in
lemma sum_dzX_etaK_le (k m : ℕ) (y : X) :
    ∑ j, ‖dzX hq j (etaK s q k m) y‖ ^ 2 ≤ Real.exp (psiK s k (q y)) := by
  simp_rw [dzX_etaK_eq hΩ hs hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, neg_sq]
  exact sq_deriv_mul_le_exp_psiK (by positivity)
    (le_add_of_nonneg_right (by positivity))

include hΩ hs in
lemma sum_dbarX_etaK_le (k m : ℕ) (y : X) :
    ∑ j, ‖dbarX hq j (etaK s q k m) y‖ ^ 2 ≤ Real.exp (psiK s k (q y)) := by
  simp_rw [dbarX_etaK_eq hΩ hs hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, neg_sq]
  exact sq_deriv_mul_le_exp_psiK (by positivity)
    (le_add_of_nonneg_left (by positivity))

lemma norm_etaK_le (k m : ℕ) (y : X) : ‖etaK s q k m y‖ ≤ 1 := by
  rw [etaK, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [smoothTransition.nonneg (s (q y) - (k + 2 + m)),
    smoothTransition.le_one (s (q y) - (k + 2 + m))]

lemma norm_one_sub_etaK_le (k m : ℕ) (y : X) : ‖1 - etaK s q k m y‖ ≤ 1 := by
  have e : 1 - etaK s q k m y = ((smoothTransition (s (q y) - (k + 2 + m)) : ℝ) : ℂ) := by
    simp [etaK]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [smoothTransition.nonneg (s (q y) - (k + 2 + m)),
    smoothTransition.le_one (s (q y) - (k + 2 + m))]

include hΩ hs hq in
lemma continuous_s_comp : Continuous fun y : X => s (q y) :=
  hs.continuousOn.comp_continuous (continuous_subtype_val.comp hq.continuous) fun y => (q y).2

include hΩ hs hq in
lemma etaK_eventually_one (k : ℕ) (y : X) :
    ∀ᶠ m in atTop, ∀ᶠ y' in 𝓝 y, etaK s q k m y' = 1 := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (s (q y))
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hO : IsOpen {y' : X | s (q y') < s (q y) + 1} :=
    isOpen_lt (continuous_s_comp hΩ hs hq) continuous_const
  filter_upwards [hO.mem_nhds (show s (q y) < s (q y) + 1 by linarith)] with y' hy'
  have hmr : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  simp only [etaK, smoothTransition.zero_of_nonpos (by linarith : s (q y') - (k + 2 + m) ≤ 0),
    sub_zero, Complex.ofReal_one]

include hΩ hs hq hfin in
lemma niceX_etaK (hsK : ∀ t : ℝ, IsCompact {z | z ∈ Ω ∧ s z ≤ t}) (k m : ℕ) :
    NiceX hq (etaK s q k m) := by
  refine ⟨smoothX_pullback hΩ hq (g := phC fun z => 1 - smoothTransition (s z - (k + 2 + m)))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.sub (smoothTransition.contDiff.comp_contDiffOn
        (hs.sub contDiffOn_const)))), ?_⟩
  haveI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  set t : ℝ := (k : ℝ) + 2 + m + 1
  have hKΩ : IsCompact (Subtype.val ⁻¹' {z | z ∈ Ω ∧ s z ≤ t} : Set Ω) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe]
    have e : {z | z ∈ Ω ∧ s z ≤ t} ∩ Ω = {z | z ∈ Ω ∧ s z ≤ t} :=
      inter_eq_left.2 fun z hz => hz.1
    rw [e]; exact hsK t
  have hK := isCompact_preimage_of_finite_covering hq hfin hKΩ
  refine HasCompactSupport.intro hK fun y hy => ?_
  have hy' : t < s (q y) := by
    by_contra h
    exact hy ⟨(q y).2, not_lt.1 h⟩
  simp only [etaK, smoothTransition.one_of_one_le (by linarith : 1 ≤ s (q y) - (k + 2 + m)),
    sub_self, Complex.ofReal_zero]

end cut

end RDom

end StableAdams.EtaleHomotopyType

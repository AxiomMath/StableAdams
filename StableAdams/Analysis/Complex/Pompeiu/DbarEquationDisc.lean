module

public import StableAdams.Analysis.Complex.Pompeiu.CauchyTransform
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The `∂̄`-equation on a disc

* `dbar_eq_zero_of_differentiableAt`: holomorphic functions satisfy `∂̄ f = 0`;
* `differentiableAt_of_dbar_eq_zero`: conversely a real-differentiable `f` with `∂̄ f = 0` is
  holomorphic (Cauchy–Riemann);
* `exists_entire_approx`: on a smaller closed disc, a holomorphic function on a disc is a uniform
  limit of entire functions (partial sums of its Taylor series).
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped Real ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  rw [dbar, dbarCLM_apply, hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [show fderiv ℂ f z I = I * fderiv ℂ f z 1 by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma differentiableAt_of_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (h0 : dbar f z = 0) : DifferentiableAt ℂ f z := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  set D := fderiv ℝ f z
  have hDI : D I = I * D 1 := by
    rw [dbar, dbarCLM_apply] at h0
    have : D 1 + I * D I = 0 := by
      have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.1 h0).resolve_left h2
    linear_combination (-I) * this + D I * Complex.I_sq
  refine ⟨(ContinuousLinearMap.id ℂ ℂ).smulRight (D 1), ?_⟩
  ext v
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hDI]
  conv_lhs => rw [← Complex.re_add_im v]
  ring

lemma differentiable_partialSum (P : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    Differentiable ℂ (P.partialSum n) := by
  unfold FormalMultilinearSeries.partialSum
  refine Differentiable.fun_sum fun i _ => ?_
  exact (((P i).contDiff (n := 1)).comp (contDiff_pi.2 fun _ => contDiff_id)).differentiable
    (by simp)

/-- **Entire approximation on a smaller disc.** -/
lemma exists_entire_approx {h : ℂ → ℂ} {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ') (hlt : ρ' < ρ)
    (hh : DifferentiableOn ℂ h (ball 0 ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z ∈ closedBall (0 : ℂ) ρ', ‖h z - p z‖ ≤ ε := by
  set σ : ℝ := (ρ' + ρ) / 2
  have hσ0 : 0 < σ := by simp only [σ]; linarith
  have hσρ : σ < ρ := by simp only [σ]; linarith
  set σn : NNReal := ⟨σ, hσ0.le⟩
  have hcl : DifferentiableOn ℂ h (closedBall 0 σn) :=
    hh.mono (closedBall_subset_ball hσρ)
  have hps := hcl.hasFPowerSeriesOnBall (by exact_mod_cast hσ0 : (0 : NNReal) < σn)
  set r' : NNReal := ⟨(ρ' + σ) / 2, by linarith⟩
  have hr' : ((r' : NNReal) : ENNReal) < (σn : ENNReal) := by
    rw [ENNReal.coe_lt_coe]
    change (ρ' + σ) / 2 < σ
    simp only [σ]; linarith
  have htu := hps.tendstoUniformlyOn hr'
  rw [Metric.tendstoUniformlyOn_iff] at htu
  obtain ⟨N, hN⟩ := (htu ε hε).exists
  refine ⟨_, differentiable_partialSum (cauchyPowerSeries h 0 σn) N, fun z hz => ?_⟩
  have hzb : z ∈ ball (0 : ℂ) r' := by
    rw [mem_ball, dist_zero_right]
    rw [mem_closedBall, dist_zero_right] at hz
    change ‖z‖ < (ρ' + σ) / 2
    simp only [σ] at *; linarith
  have := hN z hzb
  rw [zero_add, dist_eq_norm] at this
  exact this.le

lemma contDiffOn_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ ∞ f U :=
  (hf.contDiffOn hU).restrict_scalars ℝ

lemma dbar_eq_of_eventuallyEq {f f' : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] f') : dbar f z = dbar f' z := by
  rw [dbar, dbar, h.fderiv_eq]

lemma dbar_add {f f' : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f' z) :
    dbar (f + f') z = dbar f z + dbar f' z := by
  rw [dbar, dbar, dbar, fderiv_add hf hf', map_add]

lemma dbar_sub {f f' : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f' z) :
    dbar (f - f') z = dbar f z - dbar f' z := by
  rw [dbar, dbar, dbar, fderiv_sub hf hf', map_sub]

section disc

variable {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))

/-- The exhausting radii `r n = R - R / (n + 2)`. -/
def rr (R : ℝ) (n : ℕ) : ℝ := R - R / (n + 2)

include hR in
lemma rr_pos (n : ℕ) : 0 < rr R n := by
  unfold rr
  have : R / (n + 2) < R := div_lt_self hR (by norm_cast; omega)
  linarith

include hR in
lemma rr_lt (n : ℕ) : rr R n < R := by
  unfold rr
  have : 0 < R / (n + 2) := div_pos hR (by positivity)
  linarith

include hR in
lemma rr_strictMono : StrictMono (rr R) := by
  intro m n hmn
  unfold rr
  have : R / (n + 2) < R / (m + 2) :=
    div_lt_div_of_pos_left hR (by positivity) (by norm_cast; omega)
  linarith

include hR in
lemma exists_rr_gt {x : ℝ} (hx : x < R) : ∃ m, x < rr R m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (R / (R - x))
  refine ⟨m, ?_⟩
  unfold rr
  have hRx : 0 < R - x := by linarith
  have h1 : R / (R - x) < m + 2 := by linarith
  have h2 : R / (m + 2) < R - x := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hRx] at h1
    linarith
  linarith

/-- The cutoff functions. -/
def cut (R : ℝ) (hR : 0 < R) (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨rr R (n + 1), rr R (n + 2), rr_pos hR _, rr_strictMono hR (by omega)⟩

/-- The cut-off datum `ψ_n g`, smooth on `ℂ` with compact support. -/
def cutG (R : ℝ) (hR : 0 < R) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ := (cut R hR n z : ℂ) * g z

include hg in
lemma contDiff_cutG (n : ℕ) : ContDiff ℝ ∞ (cutG R hR g n) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ball (0 : ℂ) R
  · exact ((ofRealCLM.contDiff.comp (cut R hR n).contDiff).contDiffAt).mul
      (hg.contDiffAt (isOpen_ball.mem_nhds hz))
  · have hnot : z ∉ tsupport (cut R hR n) := by
      rw [ContDiffBump.tsupport_eq]
      intro hm
      apply hz
      rw [mem_closedBall, dist_zero_right] at hm
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hm (rr_lt hR _)
    have hev : cutG R hR g n =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with w hw
      simp [cutG, hw]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma hasCompactSupport_cutG (n : ℕ) : HasCompactSupport (cutG R hR g n) := by
  refine ((cut R hR n).hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)).mul_right
    (f' := g)

/-- The local solutions `f n = T (ψ_n g)`. -/
def fsol (R : ℝ) (hR : 0 < R) (g : ℂ → ℂ) (n : ℕ) : ℂ → ℂ := cauchyT (cutG R hR g n)

include hg in
lemma contDiff_fsol (n : ℕ) : ContDiff ℝ ∞ (fsol R hR g n) :=
  contDiff_cauchyT (hasCompactSupport_cutG hR n) (contDiff_cutG hR hg n)

include hg in
lemma dbar_fsol (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ rr R (n + 1)) : dbar (fsol R hR g n) z = g z := by
  rw [fsol, dbar_cauchyT_eq (hasCompactSupport_cutG hR n)
    ((contDiff_cutG hR hg n).of_le (by simp)), cutG,
    (cut R hR n).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)]
  simp

include hg in
lemma differentiableOn_fsol_sub (n : ℕ) :
    DifferentiableOn ℂ (fun z => fsol R hR g (n + 1) z - fsol R hR g n z) (ball 0 (rr R (n + 1))) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have h1 := (contDiff_fsol hR hg (n + 1)).differentiable (by simp) z
  have h0 := (contDiff_fsol hR hg n).differentiable (by simp) z
  refine (differentiableAt_of_dbar_eq_zero (h1.sub h0) ?_).differentiableWithinAt
  rw [dbar_sub h1 h0, dbar_fsol hR hg (n + 1)
    (le_of_lt (lt_trans hz (rr_strictMono hR (by omega)))), dbar_fsol hR hg n hz.le, sub_self]

end disc

section discMain

variable {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))

include hg in
lemma exists_pcorr (n : ℕ) : ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z ∈ closedBall (0 : ℂ) (rr R n),
    ‖(fsol R hR g (n + 1) z - fsol R hR g n z) - p z‖ ≤ (1 / 2 : ℝ) ^ n :=
  exists_entire_approx (rr_pos hR n).le (rr_strictMono hR (by omega))
    (differentiableOn_fsol_sub hR hg n) (by positivity)

/-- The entire corrections. -/
def pcorr (n : ℕ) : ℂ → ℂ := (exists_pcorr hR hg n).choose

lemma differentiable_pcorr (n : ℕ) : Differentiable ℂ (pcorr hR hg n) :=
  (exists_pcorr hR hg n).choose_spec.1

/-- The corrected differences. -/
def uterm (n : ℕ) (z : ℂ) : ℂ := fsol R hR g (n + 1) z - fsol R hR g n z - pcorr hR hg n z

lemma norm_uterm_le (n : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (rr R n)) :
    ‖uterm hR hg n z‖ ≤ (1 / 2 : ℝ) ^ n :=
  (exists_pcorr hR hg n).choose_spec.2 z hz

lemma differentiableOn_uterm (n : ℕ) : DifferentiableOn ℂ (uterm hR hg n) (ball 0 (rr R (n + 1))) :=
  (differentiableOn_fsol_sub hR hg n).sub (differentiable_pcorr hR hg n).differentiableOn

/-- **The global solution** `F = f₀ + Σ uₙ`. -/
def Fsol (z : ℂ) : ℂ := fsol R hR g 0 z + ∑' n, uterm hR hg n z

lemma sum_uterm (m : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.range m, uterm hR hg n z =
      fsol R hR g m z - fsol R hR g 0 z - ∑ n ∈ Finset.range m, pcorr hR hg n z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, uterm]
    ring

/-- The tail of the series. -/
def tailS (m : ℕ) (z : ℂ) : ℂ := ∑' k, uterm hR hg (k + m) z

lemma tail_bound (m k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (rr R m)) :
    ‖uterm hR hg (k + m) w‖ ≤ (1 / 2 : ℝ) ^ (k + m) := by
  refine norm_uterm_le hR hg _ ?_
  rw [mem_ball, dist_zero_right] at hw
  rw [mem_closedBall, dist_zero_right]
  exact hw.le.trans ((rr_strictMono hR).monotone (by omega))

lemma summable_geom_shift (m : ℕ) : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + m) := by
  simp_rw [pow_add]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

lemma differentiableOn_tailS (m : ℕ) : DifferentiableOn ℂ (tailS hR hg m) (ball 0 (rr R m)) :=
  differentiableOn_tsum_of_summable_norm (summable_geom_shift m)
    (fun k => (differentiableOn_uterm hR hg (k + m)).mono
      (ball_subset_ball ((rr_strictMono hR).monotone (by omega))))
    isOpen_ball fun k w hw => tail_bound hR hg m k hw

lemma summable_uterm (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rr R m)) :
    Summable fun n => uterm hR hg n z :=
  (summable_nat_add_iff m).1 (Summable.of_norm_bounded (summable_geom_shift m)
    fun k => tail_bound hR hg m k hz)

lemma Fsol_eq (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (rr R m)) :
    Fsol hR hg z = fsol R hR g m z - ∑ n ∈ Finset.range m, pcorr hR hg n z + tailS hR hg m z := by
  rw [Fsol, tailS, ← (summable_uterm hR hg m hz).sum_add_tsum_nat_add m, sum_uterm]
  ring

/-- **The `∂̄`-equation on a disc** (Dolbeault lemma, Forster 13.2): for `g` smooth on the disc `D_R`,
there is `f` smooth on `D_R` with `∂f/∂z̄ = g`. -/
theorem exists_dbar_eq_on_ball (hR : 0 < R) (hg : ContDiffOn ℝ ∞ g (ball 0 R)) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, dbar f z = g z := by
  refine ⟨Fsol hR hg, ?_, ?_⟩ <;> intro z hz <;>
    obtain ⟨m, hm⟩ := exists_rr_gt hR (by rw [mem_ball, dist_zero_right] at hz; exact hz)
  all_goals
    have hzm : z ∈ ball (0 : ℂ) (rr R m) := by rw [mem_ball, dist_zero_right]; exact hm
    have hev : Fsol hR hg =ᶠ[𝓝 z] fun w =>
        fsol R hR g m w - ∑ n ∈ Finset.range m, pcorr hR hg n w + tailS hR hg m w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hzm) fun w hw => Fsol_eq hR hg m hw
    have hP : ContDiff ℝ ∞ fun w => ∑ n ∈ Finset.range m, pcorr hR hg n w :=
      ContDiff.sum fun n _ => ((differentiable_pcorr hR hg n).contDiff (n := ∞)).restrict_scalars ℝ
    have hT : ContDiffAt ℝ ∞ (tailS hR hg m) z :=
      (contDiffOn_of_differentiableOn isOpen_ball (differentiableOn_tailS hR hg m)).contDiffAt
        (isOpen_ball.mem_nhds hzm)
  · exact (((contDiff_fsol hR hg m).contDiffAt.sub hP.contDiffAt).add hT).congr_of_eventuallyEq hev
      |>.contDiffWithinAt
  · rw [dbar_eq_of_eventuallyEq hev]
    have h1 : DifferentiableAt ℝ (fsol R hR g m) z := (contDiff_fsol hR hg m).differentiable (by simp) z
    have h2 : DifferentiableAt ℝ (fun w => ∑ n ∈ Finset.range m, pcorr hR hg n w) z :=
      hP.differentiable (by simp) z
    have h3 : DifferentiableAt ℂ (tailS hR hg m) z :=
      (differentiableOn_tailS hR hg m z hzm).differentiableAt (isOpen_ball.mem_nhds hzm)
    have h2c : DifferentiableAt ℂ (fun w => ∑ n ∈ Finset.range m, pcorr hR hg n w) z :=
      (Differentiable.fun_sum fun n _ => differentiable_pcorr hR hg n) z
    rw [show (fun w => fsol R hR g m w - ∑ n ∈ Finset.range m, pcorr hR hg n w + tailS hR hg m w) =
      (fsol R hR g m - fun w => ∑ n ∈ Finset.range m, pcorr hR hg n w) + tailS hR hg m from rfl,
      dbar_add (h1.sub h2) (h3.restrictScalars ℝ), dbar_sub h1 h2,
      dbar_eq_zero_of_differentiableAt h2c, dbar_eq_zero_of_differentiableAt h3,
      dbar_fsol hR hg m (le_of_lt (lt_trans hm (rr_strictMono hR (by omega))))]
    ring

end discMain

end Artin

end StableAdams.EtaleHomotopyType

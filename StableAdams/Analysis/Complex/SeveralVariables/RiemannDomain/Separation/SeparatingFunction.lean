module

public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.HypersurfaceComplement
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.WeylLemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.EstimateCompactSupport
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.HormanderExistence
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.PointwiseBound
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.BumpFunction
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.SheetCutoff
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.DominatedPointwiseBound
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ClosedForms
import StableAdams.Analysis.Complex.Polydisc.PowerSeries

@[expose] public section

/-!
# A holomorphic function separating a fibre

`exists_sep_fibre_X`: let `q : X → U = {Δ ≠ 0}` be a surjective finite covering and `w₀ ∈ U`.
There is `σ : X → ℂ`, holomorphic on every sheet, square-integrable against
`e^{-φ}` with `φ = log (1 + |z|²) + N log (1 + |z - w₀|²)` for some `N`, and injective on the
fibre over `w₀`.

Construction: give the sheets over a ball around `w₀` distinct constant values `a x`, through a
bump `h`. Solve `∂̄u = ∂̄h` by `hormander_X`, with the exhaustion `|z|² + |1/Δ|²` and the weight `φ`.
Then `σ` is the holomorphic representative of `h - u` (`weylX`). By the sub-mean-value inequality,
`|a x - σ x|² ≤ K θ^N` with `θ < 1`; for `N` large this is `< 1/4`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {Δ : MvPolynomial (Fin n) ℂ} {X : Type*} [TopologicalSpace X] [T2Space X]
  {q : X → UDelta Δ} (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q)

lemma one_le_norm_natCast_sub {m m' : ℕ} (h : m ≠ m') : 1 ≤ ‖(m : ℂ) - (m' : ℂ)‖ := by
  have e : (m : ℂ) - (m' : ℂ) = (((m : ℝ) - (m' : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (m : ℤ) ≠ m' := by exact_mod_cast h
  have h2 : (1 : ℤ) ≤ |(m : ℤ) - m'| := Int.one_le_abs (sub_ne_zero.2 h1)
  have h3 : ((1 : ℤ) : ℝ) ≤ ((|(m : ℤ) - m'| : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3

lemma exp_dens_le {z₀ z : Fin n → ℂ} {A : ℝ} (hA : 0 ≤ A) (N : ℕ) (h : A < rhoC z₀ z) :
    Real.exp (-(phiW z₀ N z - gamW z)) ≤ ((1 + A) ^ N)⁻¹ * Real.exp (-(-logOne (rhoC 0 z))) := by
  rw [exp_neg_phiW_sub_gamW, neg_neg, exp_logOne_rhoC]
  have h3 : (1 + A) ^ N ≤ (1 + rhoC z₀ z) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
  have h4 : ((1 + rhoC z₀ z) ^ N)⁻¹ ≤ ((1 + A) ^ N)⁻¹ := inv_anti₀ (by positivity) h3
  have h5 := one_add_rhoC_pos 0 z
  calc (1 + rhoC 0 z) * ((1 + rhoC z₀ z) ^ N)⁻¹ ≤ (1 + rhoC 0 z) * ((1 + A) ^ N)⁻¹ :=
        mul_le_mul_of_nonneg_left h4 h5.le
    _ = _ := mul_comm _ _

set_option maxHeartbeats 12800000 in
include hq hfin hsurj in
/-- **A holomorphic function on `X` separating the fibre over `w₀`.** -/
theorem exists_sep_fibre_X (w₀ : UDelta Δ) :
    ∃ σ : X → ℂ, HoloX hq σ ∧
      (∃ N : ℕ, MemLp σ 2 (wmeasX (isOpen_UDelta Δ) hq hsurj ⟨w₀, w₀.2⟩
        (phiW (w₀ : Fin n → ℂ) N))) ∧
      InjOn σ (q ⁻¹' {w₀}) := by
  classical
  have hΩ : IsOpen (UDelta Δ) := isOpen_UDelta Δ
  set hne : (UDelta Δ).Nonempty := ⟨w₀, w₀.2⟩
  haveI : Nonempty (q ⁻¹' {w₀}) := nonempty_fibre hsurj w₀
  set z₀ : Fin n → ℂ := (w₀ : Fin n → ℂ)
  set S : Finset X := (hfin w₀).toFinset
  have hS : ∀ x, x ∈ S ↔ q x = w₀ := fun x => by simp [S]
  -- labels
  let e : S ≃ Fin S.card := S.equivFin
  set a : X → ℂ := fun x => if hx : x ∈ S then (((e ⟨x, hx⟩ : ℕ)) : ℂ) else 0
  have ha : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → 1 ≤ ‖a x - a x'‖ := by
    intro x hx x' hx' hxx
    simp only [a, dite_eq_left hx, dite_eq_left hx']
    refine one_le_norm_natCast_sub fun h => hxx ?_
    have := e.injective (Fin.ext h)
    exact congrArg Subtype.val this
  -- the ball and the sheets
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_secDom hΩ hq w₀) z₀ (mem_secDom hq w₀)
  set W := ball z₀ r
  have hWs : ∀ x ∈ S, W ⊆ secDomX hq x := fun x hx => by
    rw [← secDom_eq_secDomX hq ((hS x).1 hx)]; exact hball
  have hdisj : ∀ x ∈ S, ∀ x' ∈ S, ∀ z ∈ W, sec hq x z ∈ sheet hq x' W → x = x' :=
    fun x hx x' hx' z hz h => eq_of_sec_mem_sheet hq hball ((hS x).1 hx) ((hS x').1 hx') hz h
  -- radii
  set A : ℝ := r ^ 2 / 16
  set B : ℝ := r ^ 2 / 4
  have hA : 0 < A := by positivity
  have hAB : A < B := by simp only [A, B]; nlinarith [sq_pos_of_pos hr]
  set ε : ℝ := r / (8 * (n + 1))
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hε : 0 < ε := by positivity
  have hεr : 2 * ε < r := by
    simp only [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hεn : (n : ℝ) * ε ^ 2 ≤ A / 2 := by
    have e1 : (n : ℝ) * ε ^ 2 = r ^ 2 * ((n : ℝ) / (64 * (n + 1) ^ 2)) := by
      simp only [ε]; field_simp; ring
    rw [e1]
    have e2 : (n : ℝ) / (64 * (n + 1) ^ 2) ≤ 1 / 32 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simp only [A]
    nlinarith [sq_nonneg r]
  have hcpW : cpoly z₀ (fun _ => 2 * ε) ⊆ W := cpoly_subset_ball (by linarith) hεr
  have hcpW' : cpoly z₀ (fun _ => ε) ⊆ W := fun z hz =>
    hcpW fun i => le_trans (hz i) (by linarith)
  -- the cutoff
  set G : (Fin n → ℂ) → ℂ := phC (bumpF z₀ A B)
  have hG : IsTest G := isTest_bumpF z₀ hAB
  have hGW : tsupport G ⊆ W := by
    refine (tsupport_bumpF_subset hAB).trans (closedBall_subset_ball ?_)
    rw [Real.sqrt_lt' hr]; simp only [B]; nlinarith [sq_pos_of_pos hr]
  set hcut := cutSep hq S a W G
  have hhN : NiceX hq hcut := niceX_cutSep hΩ hq a isOpen_ball hWs hG hGW
  have hval : ∀ x ∈ S, ∀ z ∈ cpoly z₀ (fun _ => ε), hcut (sec hq x z) = a x := by
    intro x hx z hz
    change cutSep hq S a W G (sec hq x z) = a x
    rw [cutSep_sec hΩ hq a hWs hdisj hx (hcpW' hz)]
    have hρ : rhoC z₀ z ≤ A := (rhoC_le_of_mem_cpoly hz).trans (by linarith)
    simp [G, phC, bumpF_of_le hAB hρ]
  -- constants
  set wK : (Fin n → ℂ) → ℝ := fun z => -logOne (rhoC 0 z)
  have hwK : ContinuousOn wK (UDelta Δ) := (contDiff_logOne_rhoC 0).continuous.neg.continuousOn
  set Kj : Fin n → ℝ := fun j =>
    (eLpNorm (dbarX hq j hcut) 2 (wmeasX hΩ hq hsurj hne wK)).toReal ^ 2
  have hKj0 : ∀ j, 0 ≤ Kj j := fun j => sq_nonneg _
  obtain ⟨C₀, hC₀⟩ := (isCompact_cpoly z₀ (fun _ => ε)).exists_bound_of_continuousOn
    ((continuous_const.add (contDiff_rhoC 0).continuous).continuousOn :
      ContinuousOn (fun z => 1 + rhoC 0 z) _)
  set Mε : ℝ := ((ε ^ 2)⁻¹ * betaB) ^ n
  have hMε : 0 ≤ Mε := by have := betaB_pos; positivity
  set Kc : ℝ := Mε * C₀ * (2 * ∑ j, Kj j)
  set θ : ℝ := (1 + A / 2) / (1 + A)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (4 * (|Kc| + 1)) by positivity) hθ1
  -- Hörmander
  set φ₀ := phiW z₀ (N : ℝ)
  have hφ₀ : ContDiffOn ℝ ∞ φ₀ (UDelta Δ) := (contDiff_phiW z₀ N).contDiffOn
  have hφ₀c : ContinuousOn φ₀ (UDelta Δ) := hφ₀.continuousOn
  obtain ⟨u, hum, hub, huw⟩ := hormander_X hΩ hq hfin hsurj hne (contDiffOn_sDelta Δ)
    (isCompact_sDelta_sublevel Δ) (ε := fun _ => 1) continuousOn_const (fun _ _ => one_pos)
    (fun z hz t => levi_sDelta Δ hz t) hφ₀ continuous_gamW.continuousOn
    (fun z _ t => hpos_phiW z₀ (Nat.cast_nonneg N) z t) hhN
  set σ : X → ℂ := fun y => hcut y - u y
  have hσm : MemLp σ 2 (wmeasX hΩ hq hsurj hne φ₀) :=
    (memLp_wmeasX_niceX hΩ hq hfin hsurj hne hhN hφ₀c).sub hum
  have hσw : ∀ j G', NiceX hq G' →
      ∫ z, pushF q (fun y => σ y * dbarX hq j G' y) z = 0 := by
    intro j G' hG'
    have h1 := integral_pushF_mul_dbarX hΩ hq hfin hsurj hhN.1 hG'.1 (Or.inr hG'.2) j
    have h2 := huw j G' hG'
    have hi1 : Integrable (pushF q fun y => hcut y * dbarX hq j G' y) :=
      integrable_pushF hΩ hq hfin hsurj (NiceX.mul_right hq hhN (hG'.1.dbarX hΩ hq j))
    have hi2 : Integrable (pushF q fun y => u y * dbarX hq j G' y) :=
      integrable_pushF_of_muX hΩ hq hfin hsurj hne
        (integrable_wmeasX_mul_niceX hΩ hq hfin hsurj hne hφ₀c hum (NiceX.dbarX hΩ hq hG' j))
    have e : (fun z => pushF q (fun y => σ y * dbarX hq j G' y) z) = fun z =>
        pushF q (fun y => hcut y * dbarX hq j G' y) z -
          pushF q (fun y => u y * dbarX hq j G' y) z := funext fun z => by
      rw [← pushF_sub hfin]; congr 1; funext y; simp only [σ]; ring
    rw [e, integral_sub hi1 hi2, h1, h2, sub_self]
  obtain ⟨σ', hσ'H, hσσ'⟩ := weylX hΩ hq hfin hsurj hne hφ₀c hσm hσw
  have hσσ'w : σ =ᵐ[wmeasX hΩ hq hsurj hne φ₀] σ' :=
    (withDensity_absolutelyContinuous _ _).ae_le hσσ'
  refine ⟨σ', hσ'H, ⟨N, hσm.ae_eq hσσ'w⟩, ?_⟩
  -- the key bound at the fibre
  have hGm : AEStronglyMeasurable u (muX hΩ hq hsurj hne) :=
    hum.aestronglyMeasurable.mono_ac (muX_ac_wmeasX hΩ hq hsurj hne hφ₀c)
  have hdens : ∀ j, eLpNorm (dbarX hq j hcut) 2
      (wmeasX hΩ hq hsurj hne fun z => φ₀ z - gamW z) ^ 2 ≤
      ENNReal.ofReal ((1 + A) ^ N)⁻¹ * eLpNorm (dbarX hq j hcut) 2 (wmeasX hΩ hq hsurj hne wK) ^ 2 := by
    intro j
    refine eLpNorm_sq_wmeasX_le_of_dens hΩ hq hfin hsurj hne (w₂ := fun z => φ₀ z - gamW z) hwK
      (hφ₀c.sub continuous_gamW.continuousOn)
      ((NiceX.dbarX hΩ hq hhN j).1.continuous hΩ hq).aestronglyMeasurable (by positivity)
      fun y hy => ?_
    have h1 := dbarJ_ne_of_dbarX_cutSep hΩ hq a isOpen_ball hWs hG hGW j hy
    have h2 : A < rhoC z₀ (q y) := by
      by_contra h
      rw [not_lt] at h
      exact h1 (dbarJ_bumpF_eq_zero hAB (Or.inl h) j)
    exact exp_dens_le hA.le N h2
  have hfinw : ∀ j, eLpNorm (dbarX hq j hcut) 2 (wmeasX hΩ hq hsurj hne wK) ≠ ⊤ := fun j =>
    eLpNorm_niceX_ne_top hΩ hq hfin hsurj hne (NiceX.dbarX hΩ hq hhN j) hwK
  have hdensR : ∀ j, (eLpNorm (dbarX hq j hcut) 2
      (wmeasX hΩ hq hsurj hne fun z => φ₀ z - gamW z)).toReal ^ 2 ≤ ((1 + A) ^ N)⁻¹ * Kj j := by
    intro j
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (hfinw j))) (hdens j)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow,
      ENNReal.toReal_pow] at h
    exact h
  have huR : (eLpNorm u 2 (wmeasX hΩ hq hsurj hne φ₀)).toReal ^ 2 ≤
      ((1 + A) ^ N)⁻¹ * (2 * ∑ j, Kj j) := by
    refine hub.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [hdensR j]
  have key : ∀ x ∈ S, ‖a x - σ' x‖ < 1 / 2 := by
    intro x hx
    set v : (Fin n → ℂ) → ℂ := fun z => a x - σ' (sec hq x z)
    have hv : DifferentiableOn ℂ v (secDomX hq x) := (differentiableOn_const _).sub (hσ'H x)
    have hsub : cpoly z₀ (fun _ => 2 * ε) ⊆ secDomX hq x := hcpW.trans (hWs x hx)
    have hpae := pushF_congr_ae hΩ hq hfin hsurj hne
      (F := fun y => ENNReal.ofReal (‖hcut y - σ' y‖ ^ 2))
      (F' := fun y => ENNReal.ofReal (‖u y‖ ^ 2)) (hσσ'.mono fun y hy => by
        simp only [← hy, σ, sub_sub_cancel])
    have hdom : ∀ᵐ z ∂volume, z ∈ cpoly z₀ (fun _ => ε) →
        ENNReal.ofReal (‖v z‖ ^ 2) ≤ pushF q (fun y => ENNReal.ofReal (‖u y‖ ^ 2)) z := by
      filter_upwards [hpae] with z hz hzc
      have hzW : z ∈ secDomX hq x := hWs x hx (hcpW' hzc)
      have hqz : ((q (sec hq x z) : UDelta Δ) : Fin n → ℂ) = z := q_sec_of_mem hq hzW
      calc ENNReal.ofReal (‖v z‖ ^ 2)
          = ENNReal.ofReal (‖hcut (sec hq x z) - σ' (sec hq x z)‖ ^ 2) := by
            simp only [v, hval x hx z hzc]
        _ ≤ pushF q (fun y => ENNReal.ofReal (‖hcut y - σ' y‖ ^ 2)) z :=
            le_pushF_ennreal hfin (G := fun y => ENNReal.ofReal (‖hcut y - σ' y‖ ^ 2)) hqz
        _ = _ := hz
    have hS' : ∀ z ∈ cpoly z₀ (fun _ => ε), Real.exp (φ₀ z) ≤ C₀ * (1 + A / 2) ^ N := by
      intro z hz
      rw [exp_phiW]
      have h1 : 1 + rhoC 0 z ≤ C₀ := by
        have := hC₀ z hz
        change ‖(1 : ℝ) + rhoC 0 z‖ ≤ C₀ at this
        rwa [Real.norm_of_nonneg (one_add_rhoC_pos 0 z).le] at this
      have h2 : (1 + rhoC z₀ z) ^ N ≤ (1 + A / 2) ^ N :=
        pow_le_pow_left₀ (one_add_rhoC_pos z₀ z).le
          (by linarith [rhoC_le_of_mem_cpoly hz]) N
      exact mul_le_mul h1 h2 (pow_nonneg (one_add_rhoC_pos z₀ z).le N)
        (by linarith [one_add_rhoC_pos 0 z])
    have hmain := ofReal_sq_norm_le_of_dom hΩ hq hfin hsurj hne (isOpen_secDomX hΩ hq x) hv hε
      (by linarith : ε < 2 * ε) hsub hGm hdom hφ₀c hS'
    have hfu : eLpNorm u 2 (wmeasX hΩ hq hsurj hne φ₀) ≠ ⊤ := hum.ne
    have hC₀0 : 0 ≤ C₀ := le_trans (norm_nonneg _) (hC₀ z₀ fun i => by simp [hε.le])
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hfu)) hmain
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at hR
    have hvz : v z₀ = a x - σ' x := by
      have hxz : z₀ = (q x : Fin n → ℂ) := by rw [(hS x).1 hx]
      simp only [v, hxz, sec_self]
    rw [hvz] at hR
    have hbound : ‖a x - σ' x‖ ^ 2 ≤ |Kc| * θ ^ N := by
      refine hR.trans ?_
      have e1 : θ ^ N = (1 + A / 2) ^ N * ((1 + A) ^ N)⁻¹ := by
        simp only [θ]; rw [div_pow, div_eq_mul_inv]
      calc Mε * (C₀ * (1 + A / 2) ^ N) * (eLpNorm u 2 (wmeasX hΩ hq hsurj hne φ₀)).toReal ^ 2
          ≤ Mε * (C₀ * (1 + A / 2) ^ N) * (((1 + A) ^ N)⁻¹ * (2 * ∑ j, Kj j)) :=
            mul_le_mul_of_nonneg_left huR (by positivity)
        _ = Kc * θ ^ N := by rw [e1]; simp only [Kc]; ring
        _ ≤ |Kc| * θ ^ N := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hlt : |Kc| * θ ^ N < 1 / 4 := by
      have h1 : |Kc| * θ ^ N ≤ |Kc| * (1 / (4 * (|Kc| + 1))) :=
        mul_le_mul_of_nonneg_left hN.le (abs_nonneg _)
      have h2 : |Kc| * (1 / (4 * (|Kc| + 1))) < 1 / 4 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg Kc]
      linarith
    nlinarith [norm_nonneg (a x - σ' x)]
  intro x hx x' hx' hxx
  by_contra hne'
  have hxS : x ∈ S := (hS x).2 hx
  have hx'S : x' ∈ S := (hS x').2 hx'
  have h1 := ha x hxS x' hx'S hne'
  have h2 := key x hxS
  have h3 := key x' hx'S
  have h4 : a x - a x' = (a x - σ' x) - (a x' - σ' x') := by rw [hxx]; ring
  have h5 : ‖a x - a x'‖ ≤ ‖a x - σ' x‖ + ‖a x' - σ' x'‖ := by
    rw [h4]; exact norm_sub_le _ _
  linarith

end RDom

end StableAdams.EtaleHomotopyType

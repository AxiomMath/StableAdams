module

public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.HypersurfaceComplement
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.WeylLemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.SheetLift
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.BumpFunction
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ClosedForms

@[expose] public section

/-!
# Helpers for the separating function

* `exp_phiW`, `exp_neg_phiW_sub_gamW`: `e^{φ} = (1+|z|²)(1+|z-z₀|²)^N` and
  `e^{-(φ-γ)} = (1+|z|²)(1+|z-z₀|²)^{-N}`.
* `rhoC_le_of_mem_cpoly`: `|z - z₀|² ≤ n ε²` on `cpoly z₀ ε`.
* The cutoff `cutSep` and its values on the sheets over `z₀`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ}

lemma one_add_rhoC_pos (c z : Fin n → ℂ) : 0 < 1 + rhoC c z := by
  linarith [rhoC_nonneg c z]

lemma exp_logOne_rhoC (c z : Fin n → ℂ) : Real.exp (logOne (rhoC c z)) = 1 + rhoC c z :=
  Real.exp_log (one_add_rhoC_pos c z)

lemma exp_phiW (z₀ : Fin n → ℂ) (N : ℕ) (z : Fin n → ℂ) :
    Real.exp (phiW z₀ N z) = (1 + rhoC 0 z) * (1 + rhoC z₀ z) ^ N := by
  rw [phiW, Real.exp_add, exp_logOne_rhoC, Real.exp_nat_mul, exp_logOne_rhoC]

lemma exp_neg_phiW_sub_gamW (z₀ : Fin n → ℂ) (N : ℕ) (z : Fin n → ℂ) :
    Real.exp (-(phiW z₀ N z - gamW z)) = (1 + rhoC 0 z) * ((1 + rhoC z₀ z) ^ N)⁻¹ := by
  have e : -(phiW z₀ N z - gamW z) = logOne (rhoC 0 z) + -((N : ℝ) * logOne (rhoC z₀ z)) := by
    simp only [phiW, gamW]; ring
  rw [e, Real.exp_add, exp_logOne_rhoC, Real.exp_neg, Real.exp_nat_mul, exp_logOne_rhoC]

lemma rhoC_le_of_mem_cpoly {z₀ z : Fin n → ℂ} {ε : ℝ} (hz : z ∈ cpoly z₀ (fun _ => ε)) :
    rhoC z₀ z ≤ n * ε ^ 2 := by
  unfold rhoC
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖z j - z₀ j‖ ^ 2 ≤ ε ^ 2 := fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hz j) 2
  have := Finset.sum_le_card_nsmul _ _ _ h
  simpa using this

variable {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

lemma secDom_eq_secDomX {x : X} {w : Ω} (hx : q x = w) [Nonempty (q ⁻¹' {w})] :
    secDom hq w = secDomX hq x := by
  subst hx; rfl

/-- The cutoff with value `a x` on the sheet through `x` over the ball. -/
def cutSep (S : Finset X) (a : X → ℂ) (W : Set (Fin n → ℂ)) (G : (Fin n → ℂ) → ℂ) (y : X) : ℂ :=
  ∑ x ∈ S, a x * lb hq x W G y

include hΩ in
lemma niceX_cutSep {S : Finset X} (a : X → ℂ) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hWs : ∀ x ∈ S, W ⊆ secDomX hq x) {G : (Fin n → ℂ) → ℂ} (hG : IsTest G)
    (hGW : tsupport G ⊆ W) : NiceX hq (cutSep hq S a W G) := by
  classical
  have h : ∀ x : S, NiceX hq fun y => a x.1 * lb hq x.1 W G y := fun x => by
    haveI : Nonempty (q ⁻¹' {q x.1}) := ⟨⟨x.1, rfl⟩⟩
    exact NiceX.const_mul hq (niceX_lb hΩ hq hW (hWs x.1 x.2) hGW hG) (a x.1)
  have := NiceX.sum hq (Finset.univ : Finset S) h
  convert this using 1
  funext y
  simp only [cutSep]
  exact (Finset.sum_coe_sort S fun x => a x * lb hq x W G y).symm

/-- **Sheets through distinct points of a fibre are disjoint.** -/
lemma eq_of_sec_mem_sheet {w : Ω} [Nonempty (q ⁻¹' {w})] {W : Set (Fin n → ℂ)}
    (hW : W ⊆ secDom hq w) {x x' : X} (hx : q x = w) (hx' : q x' = w) {z : Fin n → ℂ}
    (hz : z ∈ W) (h : sec hq x z ∈ sheet hq x' W) : x = x' := by
  obtain ⟨z', hz', he⟩ := h
  have hq1 : ((q (sec hq x' z') : Ω) : Fin n → ℂ) = z' :=
    q_sec_of_mem hq (by rw [← secDom_eq_secDomX hq hx']; exact hW hz')
  have hq2 : ((q (sec hq x z) : Ω) : Fin n → ℂ) = z :=
    q_sec_of_mem hq (by rw [← secDom_eq_secDomX hq hx]; exact hW hz)
  have hzz : z' = z := by rw [← hq1, he, hq2]
  subst hzz
  rw [sec_eq_secB hq hx, sec_eq_secB hq hx'] at he
  have := secB_index_inj hq w (hW hz) he
  exact (congrArg Subtype.val this).symm

include hΩ in
lemma cutSep_sec {S : Finset X} (a : X → ℂ) {W : Set (Fin n → ℂ)}
    (hWs : ∀ x ∈ S, W ⊆ secDomX hq x)
    (hdisj : ∀ x ∈ S, ∀ x' ∈ S, ∀ z ∈ W, sec hq x z ∈ sheet hq x' W → x = x')
    {G : (Fin n → ℂ) → ℂ} {x : X} (hx : x ∈ S) {z : Fin n → ℂ} (hz : z ∈ W) :
    cutSep hq S a W G (sec hq x z) = a x * G z := by
  classical
  unfold cutSep
  rw [Finset.sum_eq_single x]
  · rw [lb_of_mem hq (mem_image_of_mem _ hz), q_sec_of_mem hq (hWs x hx hz)]
  · intro x' hx' hne
    rw [lb_of_notMem hq fun h => hne (hdisj x hx x' hx' z hz h).symm, mul_zero]
  · intro h; exact absurd hx h

include hΩ in
lemma dbarX_cutSep {S : Finset X} (a : X → ℂ) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hWs : ∀ x ∈ S, W ⊆ secDomX hq x) {G : (Fin n → ℂ) → ℂ} (hG : IsTest G)
    (hGW : tsupport G ⊆ W) (j : Fin n) (y : X) :
    dbarX hq j (cutSep hq S a W G) y = ∑ x ∈ S, a x * lb hq x W (SCV.dbarJ j G) y := by
  have hsm : ∀ x ∈ S, SmoothX hq (lb hq x W G) := fun x hx => by
    haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
    exact (niceX_lb hΩ hq hW (hWs x hx) hGW hG).1
  have e : cutSep hq S a W G = fun y => ∑ x ∈ S, a x * lb hq x W G y := rfl
  rw [e, dbarX_sum hq S (fun x hx => (smoothX_const hq (a x)).mul' hq (hsm x hx)) j y]
  refine Finset.sum_congr rfl fun x hx => ?_
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  rw [dbarX_mul hΩ hq (smoothX_const hq (a x)) (hsm x hx) j y,
    dbarX_lb hΩ hq hW (hWs x hx) hGW j y]
  have h0 : dbarX hq j (fun _ : X => a x) y = 0 := by
    change SCV.dbarJ j (fun _ => a x) _ = 0
    rw [SCV.dbarJ, Artin.dbar]; simp
  rw [h0, zero_mul, zero_add]

include hΩ in
lemma dbarJ_ne_of_dbarX_cutSep {S : Finset X} (a : X → ℂ) {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hWs : ∀ x ∈ S, W ⊆ secDomX hq x) {G : (Fin n → ℂ) → ℂ} (hG : IsTest G)
    (hGW : tsupport G ⊆ W) (j : Fin n) {y : X} (hy : dbarX hq j (cutSep hq S a W G) y ≠ 0) :
    SCV.dbarJ j G (q y) ≠ 0 := by
  intro h0
  apply hy
  rw [dbarX_cutSep hΩ hq a hW hWs hG hGW j y]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hyx : y ∈ sheet hq x W
  · rw [lb_of_mem hq hyx, h0, mul_zero]
  · rw [lb_of_notMem hq hyx, mul_zero]

end RDom

end StableAdams.EtaleHomotopyType

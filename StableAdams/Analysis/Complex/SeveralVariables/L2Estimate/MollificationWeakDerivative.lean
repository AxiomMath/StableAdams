module

public import StableAdams.Analysis.Complex.Wirtinger.Basic
public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MollificationHolomorphic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Mollification commutes with the weak divergence

`sum_dzJ_moll_of_weak`: if `∑ⱼ ∫ uⱼ · ∂φ/∂z_j = -∫ v · φ` for all test functions `φ` (`IsTest`;
i.e. `∑ⱼ ∂ⱼ uⱼ = v` weakly), then `∑ⱼ ∂(moll ε uⱼ)/∂z_j = moll ε v`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff Convolution

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV
open Artin (mulL)

variable {n : ℕ}

/-- Test functions on `ℂⁿ`. -/
def IsTest (φ : (Fin n → ℂ) → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

lemma isTest_reflect {ε : ℝ} (hε : 0 < ε) (z : Fin n → ℂ) : IsTest fun s => molC ε (z - s) :=
  ⟨(contDiff_molC ε).comp (contDiff_const.sub contDiff_id),
    (hasCompactSupport_molC hε).comp_homeomorph (Homeomorph.subLeft z)⟩

lemma moll_eq_conv' (u : (Fin n → ℂ) → ℂ) (ε : ℝ) (z : Fin n → ℂ) :
    moll ε u z = (u ⋆[mulL, volume] molC ε) z := by
  simp only [moll, convolution_def, mulL, ContinuousLinearMap.mul_apply']

/-- `∂/∂z_j` of a convolution with the mollifier. -/
lemma dzJ_conv {f : (Fin n → ℂ) → ℂ} (hf : LocallyIntegrable f) {ε : ℝ} (hε : 0 < ε)
    (j : Fin n) (z : Fin n → ℂ) :
    dzJ j (f ⋆[mulL, volume] molC ε) z = ∫ t, f t * dzJ j (molC ε) (z - t) := by
  have hcg := hasCompactSupport_molC (n := n) hε
  have hg1 : ContDiff ℝ 1 (molC (n := n) ε) := (contDiff_molC ε).of_le (by simp)
  have hD := hcg.hasFDerivAt_convolution_right mulL hf hg1 z
  have hcd : HasCompactSupport (fderiv ℝ (molC (n := n) ε)) := hcg.fderiv ℝ
  have hcc : Continuous (fderiv ℝ (molC (n := n) ε)) := (contDiff_molC ε).continuous_fderiv (by simp)
  rw [dzJ_apply', hD.fderiv]
  rw [convolution_precompR_apply (L := mulL) hf hcd hcc,
    convolution_precompR_apply (L := mulL) hf hcd hcc, convolution_def, convolution_def]
  have hint : ∀ v : Fin n → ℂ,
      Integrable fun t => mulL (f t) (fderiv ℝ (molC ε) (z - t) v) := by
    intro v
    have hs2 : HasCompactSupport fun a => fderiv ℝ (molC (n := n) ε) a v :=
      hcd.comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)
    have hc2 : Continuous fun a => fderiv ℝ (molC (n := n) ε) a v :=
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp hcc
    exact hs2.convolutionExists_right mulL hf hc2 z
  rw [← integral_const_mul, ← integral_sub (hint _) ((hint _).const_mul Complex.I),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [dzJ_apply']
  simp only [mulL, ContinuousLinearMap.mul_apply']
  ring

lemma dzJ_reflect (ε : ℝ) (j : Fin n) (z t : Fin n → ℂ) :
    dzJ j (fun s => molC ε (z - s)) t = -dzJ j (molC ε) (z - t) := by
  have hdg := (contDiff_molC (n := n) ε).differentiable (by simp) (z - t)
  have hd : HasFDerivAt (fun s => molC ε (z - s)) (-(fderiv ℝ (molC ε) (z - t))) t := by
    have h1 := hdg.hasFDerivAt.comp t ((hasFDerivAt_const z t).sub (hasFDerivAt_id t))
    refine h1.congr_fderiv ?_
    ext v; simp
  rw [dzJ_apply', dzJ_apply', hd.fderiv]
  simp only [neg_apply]
  ring

/-- **The divergence `∑ⱼ ∂ⱼ uⱼ` commutes with mollification.** -/
theorem sum_dzJ_moll_of_weak {u : Fin n → (Fin n → ℂ) → ℂ} {v : (Fin n → ℂ) → ℂ}
    (hu : ∀ j, LocallyIntegrable (u j))
    (hweak : ∀ φ, IsTest φ → ∑ j, ∫ z, u j z * dzJ j φ z = -∫ z, v z * φ z) {ε : ℝ}
    (hε : 0 < ε) (z : Fin n → ℂ) : ∑ j, dzJ j (moll ε (u j)) z = moll ε v z := by
  have he : ∀ j, moll ε (u j) = (u j ⋆[mulL, volume] molC ε) := fun j =>
    funext fun z => moll_eq_conv' (u j) ε z
  simp_rw [he, dzJ_conv (hu _) hε _ z]
  have : ∀ j t, u j t * dzJ j (molC ε) (z - t) = -(u j t * dzJ j (fun s => molC ε (z - s)) t) :=
    fun j t => by rw [dzJ_reflect]; ring
  simp_rw [this, integral_neg]
  rw [Finset.sum_neg_distrib, hweak _ (isTest_reflect hε z), neg_neg]
  rfl

end L2

end StableAdams.EtaleHomotopyType

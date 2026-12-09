module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.GenericCoordinates
import StableAdams.Analysis.Complex.LiouvilleSeveralVariables
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.LinearCoordinateChange
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.RiemannExtension

@[expose] public section

/-!
# Moderate growth with separate exponents

`exists_poly_of_moderate2`: if `f` is holomorphic on `{Δ ≠ 0}` with
`|Δ(z)|^b |f(z)| ≤ C (1 + ‖z‖)^a`, then `Δ^b f` is a polynomial.
-/

noncomputable section

open Set Filter Topology Metric

namespace StableAdams.EtaleHomotopyType

namespace SCV

variable {n : ℕ}

/-- **Moderate growth implies algebraic** (in `n + 1` variables). -/
theorem exists_poly_of_moderate2_succ {Δ : MvPolynomial (Fin (n + 1)) ℂ} (hΔ : Δ ≠ 0)
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f {z | MvPolynomial.eval z Δ ≠ 0})
    {C : ℝ} {a b : ℕ}
    (hb : ∀ z, MvPolynomial.eval z Δ ≠ 0 →
      ‖MvPolynomial.eval z Δ‖ ^ b * ‖f z‖ ≤ C * (1 + ‖z‖) ^ a) :
    ∃ P : MvPolynomial (Fin (n + 1)) ℂ, ∀ z, MvPolynomial.eval z Δ ≠ 0 →
      MvPolynomial.eval z Δ ^ b * f z = MvPolynomial.eval z P := by
  classical
  obtain ⟨Φ, hΦ⟩ := AnalyticLocal.exists_linear_coords hΔ
  set L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap (Φ : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
  have hL : ∀ z, L z = Φ z := fun z => rfl
  have hev := differentiable_eval Δ
  have hΩ : IsOpen {z : Fin (n + 1) → ℂ | MvPolynomial.eval z Δ ≠ 0} :=
    isOpen_ne_fun hev.continuous continuous_const
  set Z : Set (Fin (n + 1) → ℂ) := {z | MvPolynomial.eval (L z) Δ = 0}
  set G : (Fin (n + 1) → ℂ) → ℂ := fun z => MvPolynomial.eval (L z) Δ ^ b * f (L z)
  have hZ : IsClosed Z := isClosed_eq (hev.continuous.comp L.continuous) continuous_const
  have hGd : DifferentiableOn ℂ G (univ \ Z) := by
    intro z hz
    have hz' : MvPolynomial.eval (L z) Δ ≠ 0 := hz.2
    have h1 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (L z) Δ) z :=
      (hev (L z)).comp z L.differentiableAt
    have h2 : DifferentiableAt ℂ (fun z => f (L z)) z :=
      (hf.differentiableAt (hΩ.mem_nhds hz')).comp z L.differentiableAt
    exact ((h1.pow b).mul h2).differentiableWithinAt
  have hGb : ∀ z ∉ Z, ‖G z‖ ≤ C * (1 + ‖L‖) ^ a * (1 + ‖z‖) ^ a := by
    intro z hz
    have hz' : MvPolynomial.eval (L z) Δ ≠ 0 := hz
    have h1 := hb (L z) hz'
    have hC : 0 ≤ C := by
      have : 0 ≤ C * (1 + ‖L z‖) ^ a := (by positivity : (0 : ℝ) ≤ _).trans h1
      exact nonneg_of_mul_nonneg_left this (by positivity)
    simp only [G, norm_mul, norm_pow]
    refine h1.trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
    have := L.le_opNorm z
    nlinarith [norm_nonneg z, norm_nonneg L]
  have hsl : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | Function.update w j t ∈ Z}.Finite :=
    fun w j => hΦ w j
  obtain ⟨F, hFc, hFs, hFeq⟩ := riemann_extension (U := univ) isOpen_univ hZ hsl hGd.continuousOn
    (sepHolOn_of_differentiableOn (isOpen_univ.sdiff hZ) hGd) (fun p _ => by
      refine ⟨ball p 1, ball_mem_nhds p one_pos, ⟨C * (1 + ‖L‖) ^ a * (1 + (‖p‖ + 1)) ^ a, ?_⟩⟩
      rintro _ ⟨z, ⟨hz, hzZ⟩, rfl⟩
      refine (hGb z hzZ).trans ?_
      have hC : 0 ≤ C * (1 + ‖L‖) ^ a := by
        by_contra hneg
        push Not at hneg
        have := (norm_nonneg _).trans (hGb z hzZ)
        have hpos : 0 < (1 + ‖z‖) ^ a := by positivity
        nlinarith
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
      have : ‖z‖ ≤ ‖p‖ + 1 := by
        have h := norm_le_norm_add_norm_sub' z p
        rw [mem_ball, dist_eq_norm] at hz
        linarith
      linarith)
  -- the growth bound everywhere, by density
  have hFcont : Continuous F := continuousOn_univ.1 hFc
  have hFb : ∀ z, ‖F z‖ ≤ C * (1 + ‖L‖) ^ a * (1 + ‖z‖) ^ a := by
    intro z
    have hS : IsClosed {z : Fin (n + 1) → ℂ | ‖F z‖ ≤ C * (1 + ‖L‖) ^ a * (1 + ‖z‖) ^ a} :=
      isClosed_le hFcont.norm (continuous_const.mul ((continuous_const.add continuous_norm).pow a))
    have hsub : univ \ Z ⊆ {z : Fin (n + 1) → ℂ | ‖F z‖ ≤ C * (1 + ‖L‖) ^ a * (1 + ‖z‖) ^ a} := by
      intro w hw
      simp only [mem_ofPred_eq]
      rw [hFeq hw]
      exact hGb w hw.2
    have hz : z ∈ closure (univ \ Z) :=
      mem_closure_iff_nhdsWithin_neBot.2 (nhdsWithin_diff_neBot isOpen_univ hsl (mem_univ z))
    exact hS.closure_subset_iff.2 hsub hz
  obtain ⟨P', hP'⟩ := eq_polynomial_of_growth hFcont hFs hFb
  obtain ⟨P, hP⟩ := exists_poly_comp_linear (Φ.symm : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) P'
  refine ⟨P, fun x hx => ?_⟩
  have hLx : L (Φ.symm x) = x := by rw [hL]; exact Φ.apply_symm_apply x
  have hnot : Φ.symm x ∉ Z := by
    change ¬ (MvPolynomial.eval (L (Φ.symm x)) Δ = 0)
    rw [hLx]; exact hx
  rw [hP, LinearEquiv.coe_coe, ← hP', hFeq ⟨mem_univ _, hnot⟩]
  simp only [G, hLx]

/-- **Moderate growth implies algebraic**, with separate exponents. -/
theorem exists_poly_of_moderate2 : ∀ {n : ℕ} {Δ : MvPolynomial (Fin n) ℂ}, Δ ≠ 0 →
    ∀ {f : (Fin n → ℂ) → ℂ}, DifferentiableOn ℂ f {z | MvPolynomial.eval z Δ ≠ 0} →
    ∀ {C : ℝ} {a b : ℕ}, (∀ z, MvPolynomial.eval z Δ ≠ 0 →
      ‖MvPolynomial.eval z Δ‖ ^ b * ‖f z‖ ≤ C * (1 + ‖z‖) ^ a) →
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, MvPolynomial.eval z Δ ≠ 0 →
      MvPolynomial.eval z Δ ^ b * f z = MvPolynomial.eval z P
  | 0, Δ, _, f, _, _, _, b, _ => by
    refine ⟨MvPolynomial.C (MvPolynomial.eval 0 Δ ^ b * f 0), fun z _ => ?_⟩
    rw [Subsingleton.elim z 0, MvPolynomial.eval_C]
  | _ + 1, _, hΔ, _, hf, _, _, _, hb => exists_poly_of_moderate2_succ hΔ hf hb

end SCV

end StableAdams.EtaleHomotopyType

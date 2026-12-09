module

public import StableAdams.Analysis.Complex.Germ.AtPoint
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermTensorIdempotent
import StableAdams.Analysis.Complex.Germ.AtOrigin
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic germ ring is a domain containing the polynomials

* `anGermAt_eq_zero_or_eq_zero`: `anGermAt y₀` has no zero divisors, hence is a domain (identity
  theorem on a ball).
* `polyAt_injective`: `polyAt y₀ : ℂ[y] → anGermAt y₀` is injective (identity theorem on `ℂⁿ`).
-/

noncomputable section

open Filter Topology Metric

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ}

/-- **Analytic germs have no zero divisors.** -/
theorem anGermAt_eq_zero_or_eq_zero {y₀ : Fin n → ℂ} {a b : anGermAt y₀} (hab : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  set fa := anGermAt.rep a
  set fb := anGermAt.rep b
  have hfa := anGermAt.rep_analyticAt a
  have hfb := anGermAt.rep_analyticAt b
  have hgerm : ∀ c : anGermAt y₀, c = 0 ↔ anGermAt.rep c =ᶠ[𝓝 y₀] 0 := by
    intro c
    constructor
    · intro hc
      refine Germ.coe_eq.1 ?_
      rw [anGermAt.rep_germ, hc]
      rfl
    · intro hc
      apply Subtype.ext
      rw [← anGermAt.rep_germ c]
      exact Germ.coe_eq.2 hc
  have hprod : fa * fb =ᶠ[𝓝 y₀] 0 := by
    have h1 : ((fa * fb : (Fin n → ℂ) → ℂ) : Germ (𝓝 y₀) ℂ) = ((a * b : anGermAt y₀) : Germ _ ℂ) := by
      rw [Germ.coe_mul, anGermAt.rep_germ, anGermAt.rep_germ]; rfl
    rw [hab] at h1
    exact Germ.coe_eq.1 h1
  -- a ball where everything is analytic and the product vanishes
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hfa.eventually_analyticAt.and (hfb.eventually_analyticAt.and hprod))
  have hU : IsPreconnected (ball y₀ ε) := (convex_ball y₀ ε).isPreconnected
  have hfaU : AnalyticOnNhd ℂ fa (ball y₀ ε) := fun y hy => (hball y hy).1
  have hfbU : AnalyticOnNhd ℂ fb (ball y₀ ε) := fun y hy => (hball y hy).2.1
  -- a point of the ball where `fa ≠ 0`
  obtain ⟨y₁, hy₁, hfa₁⟩ : ∃ y₁ ∈ ball y₀ ε, fa y₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    rw [hgerm]
    filter_upwards [ball_mem_nhds y₀ hε] with y hy using h y hy
  have hfb₁ : fb =ᶠ[𝓝 y₁] 0 := by
    filter_upwards [(hfaU y₁ hy₁).continuousAt.eventually_ne hfa₁,
      isOpen_ball.mem_nhds hy₁] with y hy hyU
    have := (hball y hyU).2.2
    simp only [Pi.mul_apply, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hy
  have hzero := hfbU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hy₁ hfb₁
  apply hb
  rw [hgerm]
  filter_upwards [ball_mem_nhds y₀ hε] with y hy using hzero hy

instance (y₀ : Fin n → ℂ) : NoZeroDivisors (anGermAt y₀) :=
  ⟨fun h => anGermAt_eq_zero_or_eq_zero h⟩

instance (y₀ : Fin n → ℂ) : IsDomain (anGermAt y₀) :=
  NoZeroDivisors.to_isDomain _

/-- **Polynomials are determined by their germs.** -/
theorem polyAt_injective (y₀ : Fin n → ℂ) : Function.Injective (polyAt y₀) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hev : (fun y => MvPolynomial.eval y p) =ᶠ[𝓝 y₀] 0 :=
    Germ.coe_eq.1 (congrArg Subtype.val hp)
  have han : AnalyticOnNhd ℂ (fun y : Fin n → ℂ => MvPolynomial.eval y p) Set.univ :=
    fun y _ => by simpa using analyticAt_mvPolynomial_eval p 0 y
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ y₀) hev
  exact MvPolynomial.funext fun y => by simpa using hz (Set.mem_univ y)

end AnalyticLocal

end StableAdams.EtaleHomotopyType

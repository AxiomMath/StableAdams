module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import StableAdams.Analysis.Complex.RiemannSurface.RiemannSphere
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.MeromorphicPrescribedPole
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separation of fibre points by functions with poles over `∞`

Let `X` be a compact Hausdorff one-dimensional complex manifold with a holomorphic `q : X → RS`, and
let `x₁ ≠ x₂` with `q x₁ = q x₂` such that the chart at `x₁` is `chart0 ∘ q` (as at the points of a
covering in `exists_compact_model`). Put `T = chart0 ∘ q`.

**`exists_sep_fibre`**: there is `G : X → ℂ`, holomorphic on `q⁻¹(ℂ)`, with `G x₁ ≠ 0`, `G x₂ = 0`, and
`‖G x‖ ≤ K (1 + ‖T x‖)^L` on `q⁻¹(ℂ)`. Construction: `G = (T - T x₁)^{M+1} F` for the Forster 14.12
function `F` with a single pole of exact order `M + 1` at `x₁`.
-/

noncomputable section

open Set Topology Filter Metric OnePoint
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

instance isManifold_RS_one : IsManifold 𝓘(ℂ) 1 RS := IsManifold.of_le le_top

lemma chart0_mem_atlas : chart0 ∈ atlas ℂ RS := Or.inl rfl

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [CompactSpace X]

/-- **Separation of two points of a fibre by a function with poles only over `∞`.** -/
theorem exists_sep_fibre {q : X → RS} (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) {x₁ x₂ : X}
    (hne : x₁ ≠ x₂) (h12 : q x₁ = q x₂)
    (hchart : ∀ y ∈ (chartAt ℂ x₁).source, q y ∈ range ((↑) : ℂ → RS) ∧ chartAt ℂ x₁ y = chart0 (q y)) :
    ∃ G : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (q ⁻¹' range ((↑) : ℂ → RS)) ∧ G x₁ ≠ 0 ∧ G x₂ = 0 ∧
      ∃ K : ℝ, ∃ L : ℕ, ∀ x ∈ q ⁻¹' range ((↑) : ℂ → RS), ‖G x‖ ≤ K * (1 + ‖chart0 (q x)‖) ^ L := by
  classical
  haveI : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  set T : X → ℂ := fun x => chart0 (q x) with hT
  set e := chartAt ℂ x₁ with he
  have hx₁ : x₁ ∈ e.source := mem_chart_source ℂ x₁
  have hTe : ∀ y ∈ e.source, e y = T y := fun y hy => (hchart y hy).2
  have hΩo : IsOpen (q ⁻¹' range ((↑) : ℂ → RS)) := isOpen_range_coe.preimage hq.continuous
  have hTd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T (q ⁻¹' range ((↑) : ℂ → RS)) := by
    intro x hx
    have h1 : q x ∈ chart0.source := by rw [chart0_source]; exact hx
    exact ((mdifferentiableAt_atlas chart0_mem_atlas h1).comp x (hq x)).mdifferentiableWithinAt
  obtain ⟨nb, hn⟩ := exists_meromorphic_pole (X := X)
  obtain ⟨F, hFd, -, M, -, c, G₁, hc, hG₁, hFeq⟩ := hn x₁
  -- the local formula near `x₁`
  let H : X → ℂ := fun x => (T x - T x₁) ^ (M + 1) * G₁ x + ∑ k : Fin (M + 1), c k * (T x - T x₁) ^ (M - k.val)
  let G : X → ℂ := fun x => if x = x₁ then c (Fin.last M) else (T x - T x₁) ^ (M + 1) * F x
  have hTinj : ∀ y ∈ e.source, y ≠ x₁ → T y - T x₁ ≠ 0 := fun y hy hyx => by
    rw [← hTe y hy, ← hTe x₁ hx₁]
    exact sub_ne_zero.2 fun h => hyx (e.injOn hy hx₁ h)
  have hGH : ∀ y ∈ e.source, G y = H y := by
    intro y hy
    by_cases hyx : y = x₁
    · subst hyx
      simp only [G, H, ite_true, sub_self]
      rw [zero_pow (by omega), zero_mul, zero_add, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
      rw [Finset.sum_eq_zero, zero_add]
      intro k _
      rw [zero_pow (by omega), mul_zero]
    · simp only [G, H, hyx, ite_false]
      have hw := hTinj y hy hyx
      rw [hFeq y hy hyx, hTe y hy, hTe x₁ hx₁, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.val + 1 ≤ M + 1 := k.2
      rw [mul_left_comm, ← div_eq_mul_inv]
      congr 1
      rw [div_eq_iff (pow_ne_zero _ hw), ← pow_add, show M - k.val + (k.val + 1) = M + 1 by omega]
  have hHd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H e.source := by
    have hsub : e.source ⊆ q ⁻¹' range ((↑) : ℂ → RS) := fun y hy => (hchart y hy).1
    have hT1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => T x - T x₁) e.source :=
      (hTd.mono hsub).sub mdifferentiableOn_const
    refine (((hT1.pow (M + 1)).mul hG₁).add ?_)
    have := MDifferentiableOn.sum (t := Finset.univ) (s := e.source)
      (f := fun k : Fin (M + 1) => fun x => c k * (T x - T x₁) ^ (M - k.val))
      fun k _ => mdifferentiableOn_const.mul (hT1.pow _)
    refine this.congr fun x _ => ?_
    simp [Finset.sum_apply]
  have hGd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (q ⁻¹' range ((↑) : ℂ → RS)) := by
    intro x hx
    by_cases hxe : x ∈ e.source
    · have heq : G =ᶠ[𝓝 x] H := by
        filter_upwards [e.open_source.mem_nhds hxe] with y hy using hGH y hy
      exact ((hHd x hxe).mdifferentiableAt (e.open_source.mem_nhds hxe)).congr_of_eventuallyEq
        heq |>.mdifferentiableWithinAt
    · have hxx : x ≠ x₁ := fun h => hxe (h ▸ hx₁)
      have heq : G =ᶠ[𝓝 x] fun y => (T y - T x₁) ^ (M + 1) * F y := by
        filter_upwards [isOpen_ne.mem_nhds hxx] with y hy
        simp [G, hy]
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => T y - T x₁) x :=
        ((hTd x hx).mdifferentiableAt (hΩo.mem_nhds hx)).sub mdifferentiableAt_const
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
        (hFd x hxx).mdifferentiableAt (isOpen_ne.mem_nhds hxx)
      exact ((h1.pow (M + 1)).mul h2).congr_of_eventuallyEq heq |>.mdifferentiableWithinAt
  refine ⟨G, hGd, by simp [G, hc], ?_, ?_⟩
  · have hT12 : T x₂ = T x₁ := by simp only [T, h12]
    simp [G, hne.symm, hT12]
  · -- growth
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x₁) (e.map_source hx₁)
    set r' := r / 2
    have hr' : 0 < r' := by positivity
    have hcb : closedBall (e x₁) r' ⊆ e.target := (closedBall_subset_ball (half_lt_self hr)).trans hball
    set Vc := e.symm '' closedBall (e x₁) r'
    have hVc : IsCompact Vc :=
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hcb)
    have hVs : Vc ⊆ e.source := by rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hcb hw)
    set Vo := e.symm '' ball (e x₁) r'
    have hVoo : IsOpen Vo := e.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall).trans hcb)
    have hx₁Vo : x₁ ∈ Vo := ⟨e x₁, mem_ball_self hr', e.left_inv hx₁⟩
    have hGc : ContinuousOn G Vc := fun x hx =>
      ((hHd x (hVs hx)).mdifferentiableAt (e.open_source.mem_nhds (hVs hx))).continuousAt.congr
        (by filter_upwards [e.open_source.mem_nhds (hVs hx)] with y hy using (hGH y hy).symm)
        |>.continuousWithinAt
    obtain ⟨K₁, hK₁⟩ := hVc.exists_bound_of_continuousOn hGc
    have hKc : IsCompact (Voᶜ) := hVoo.isClosed_compl.isCompact
    have hFc : ContinuousOn F (Voᶜ) := fun x hx =>
      ((hFd x (fun h => hx (h ▸ hx₁Vo))).mdifferentiableAt
        (isOpen_ne.mem_nhds fun h => hx (h ▸ hx₁Vo))).continuousAt.continuousWithinAt
    obtain ⟨K₂, hK₂⟩ := hKc.exists_bound_of_continuousOn hFc
    refine ⟨|K₁| + |K₂| * (1 + ‖T x₁‖) ^ (M + 1), M + 1, fun x hx => ?_⟩
    have h1 : 1 ≤ (1 + ‖chart0 (q x)‖) ^ (M + 1) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    by_cases hxV : x ∈ Vo
    · have := hK₁ x ⟨_, ball_subset_closedBall hxV.choose_spec.1, hxV.choose_spec.2⟩
      calc ‖G x‖ ≤ |K₁| := this.trans (le_abs_self _)
        _ ≤ |K₁| * (1 + ‖chart0 (q x)‖) ^ (M + 1) := le_mul_of_one_le_right (abs_nonneg _) h1
        _ ≤ _ := by
          rw [add_mul]
          exact le_add_of_nonneg_right (by positivity)
    · have hxx : x ≠ x₁ := fun h => hxV (h ▸ hx₁Vo)
      have hF := (hK₂ x hxV).trans (le_abs_self _)
      have hG : G x = (T x - T x₁) ^ (M + 1) * F x := by simp [G, hxx]
      have hsum : ‖T x - T x₁‖ ≤ (1 + ‖T x₁‖) * (1 + ‖T x‖) := by
        have := norm_sub_le (T x) (T x₁)
        nlinarith [norm_nonneg (T x), norm_nonneg (T x₁)]
      calc ‖G x‖ = ‖T x - T x₁‖ ^ (M + 1) * ‖F x‖ := by rw [hG, norm_mul, norm_pow]
        _ ≤ ((1 + ‖T x₁‖) * (1 + ‖T x‖)) ^ (M + 1) * |K₂| :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsum _) hF (norm_nonneg _) (by positivity)
        _ = |K₂| * (1 + ‖T x₁‖) ^ (M + 1) * (1 + ‖chart0 (q x)‖) ^ (M + 1) := by rw [mul_pow]; ring
        _ ≤ _ := by
          rw [add_mul]
          exact le_add_of_nonneg_left (by positivity)

end Artin

end StableAdams.EtaleHomotopyType

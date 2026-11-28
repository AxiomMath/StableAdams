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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.H1FiniteDimensional
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.MeromorphicPrescribedPole
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.FiberSeparation
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separation of fibre points at branch points

Let `X` be a compact Hausdorff one-dimensional complex manifold with a holomorphic `q : X → RS` with
finite fibres. Put `Ω = q⁻¹(ℂ)` and `T = chart0 ∘ q`.

**`exists_sep_fibre_any`**: for `x₁ ≠ x₂` with `q x₁ = q x₂ ∈ ℂ` (no condition on the chart at `x₁`:
`x₁` may be a branch point of `q`) there is `G : X → ℂ`, holomorphic on `Ω`, with `G x₁ ≠ 0`,
`G x₂ = 0`, and `‖G x‖ ≤ K (1 + ‖T x‖)^L` on `Ω`.

Proof: in the chart `w` at `x₁`, `T - T x₁ = (w - w₁)^n g(w)` with `g(w₁) ≠ 0` and `n ≥ 1` (finite
fibres exclude `T` locally constant). Let `F` be the Forster 14.12 function with one pole of exact order
`M + 1` at `x₁`. Then `G = (T - T x₁)^{M+1} F^n`, filled in at `x₁`, is holomorphic, and its value at
`x₁` is `g(w₁)^{M+1} c_M^n ≠ 0`. This generalizes `exists_sep_fibre`, where `n = 1` by assumption.
-/

noncomputable section

open Set Topology Filter Metric OnePoint
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [CompactSpace X]

lemma eq_of_chart0_eq {a b : RS} (ha : a ∈ range ((↑) : ℂ → RS)) (hb : b ∈ range ((↑) : ℂ → RS))
    (h : chart0 a = chart0 b) : a = b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [chart0_coe, chart0_coe] at h
  rw [h]

/-- **Separation of two points of a finite fibre over `ℂ`, at arbitrary (possibly branched) points.** -/
theorem exists_sep_fibre_any {q : X → RS} (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hfin : ∀ y, (q ⁻¹' {y}).Finite) {x₁ x₂ : X} (hne : x₁ ≠ x₂) (h12 : q x₁ = q x₂)
    (hx₁ : q x₁ ∈ range ((↑) : ℂ → RS)) :
    ∃ G : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (q ⁻¹' range ((↑) : ℂ → RS)) ∧ G x₁ ≠ 0 ∧ G x₂ = 0 ∧
      ∃ K : ℝ, ∃ L : ℕ, ∀ x ∈ q ⁻¹' range ((↑) : ℂ → RS), ‖G x‖ ≤ K * (1 + ‖chart0 (q x)‖) ^ L := by
  classical
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  set Ω := q ⁻¹' range ((↑) : ℂ → RS) with hΩ
  set T : X → ℂ := fun x => chart0 (q x) with hT
  set e := chartAt ℂ x₁ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x₁
  set w₁ := e x₁ with hw₁
  have hx₁e : x₁ ∈ e.source := mem_chart_source ℂ x₁
  have hΩo : IsOpen Ω := isOpen_range_coe.preimage hq.continuous
  have hTd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T Ω := by
    intro x hx
    have h1 : q x ∈ chart0.source := by rw [chart0_source]; exact hx
    exact ((mdifferentiableAt_atlas chart0_mem_atlas h1).comp x (hq x)).mdifferentiableWithinAt
  -- the local function in the chart at `x₁`
  set U := e.target ∩ e.symm ⁻¹' Ω with hU
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm hΩo
  have hw₁U : w₁ ∈ U := ⟨e.map_source hx₁e, by
    change e.symm (e x₁) ∈ Ω
    rw [e.left_inv hx₁e]; exact hx₁⟩
  have hUd : DifferentiableOn ℂ (T ∘ e.symm) U := by
    have h := (mdiffOn_iff_chart hea (inter_subset_left : e.source ∩ Ω ⊆ e.source)).1
      (hTd.mono inter_subset_right)
    rwa [e.image_source_inter_eq'] at h
  have hτ : AnalyticAt ℂ (fun w => T (e.symm w) - T x₁) w₁ :=
    (hUd.sub_const (T x₁)).analyticAt (hUo.mem_nhds hw₁U)
  have hnz : ¬∀ᶠ w in 𝓝 w₁, T (e.symm w) - T x₁ = 0 := by
    intro hev
    have hmem : {w | T (e.symm w) - T x₁ = 0} ∩ U ∈ 𝓝 w₁ := inter_mem hev (hUo.mem_nhds hw₁U)
    have hinf := infinite_of_mem_nhds w₁ hmem
    have himg : (e.symm '' ({w | T (e.symm w) - T x₁ = 0} ∩ U)).Infinite :=
      hinf.image (e.symm.injOn.mono fun w hw => hw.2.1)
    refine himg ((hfin (q x₁)).subset ?_)
    rintro _ ⟨w, ⟨hw0, hwU⟩, rfl⟩
    exact eq_of_chart0_eq hwU.2 hx₁ (sub_eq_zero.1 hw0)
  obtain ⟨n, g, hg, hg0, hgeq⟩ := hτ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hn : n ≠ 0 := by
    rintro rfl
    have := hgeq.self_of_nhds
    simp only [pow_zero, one_smul] at this
    rw [show e.symm w₁ = x₁ from e.left_inv hx₁e, sub_self] at this
    exact hg0 this.symm
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hgeq.and (hg.eventually_analyticAt.and (hUo.mem_nhds hw₁U)))
  have hbU : ball w₁ ρ ⊆ U := fun w hw => (hball w hw).2.2
  have hgd : DifferentiableOn ℂ g (ball w₁ ρ) := fun w hw =>
    (hball w hw).2.1.differentiableAt.differentiableWithinAt
  set N := e.source ∩ e ⁻¹' ball w₁ ρ with hN
  have hNo : IsOpen N := e.isOpen_inter_preimage isOpen_ball
  have hx₁N : x₁ ∈ N := ⟨hx₁e, mem_preimage.2 (mem_ball_self hρ)⟩
  have hNs : N ⊆ e.source := inter_subset_left
  have hNΩ : N ⊆ Ω := fun y hy => by
    have := (hbU hy.2).2
    rwa [mem_preimage, e.left_inv hy.1] at this
  have hTN : ∀ y ∈ N, T y - T x₁ = (e y - w₁) ^ n * g (e y) := fun y hy => by
    have := (hball (e y) hy.2).1
    rwa [e.left_inv hy.1, smul_eq_mul] at this
  -- the pole function
  obtain ⟨nb, hnb⟩ := exists_meromorphic_pole (X := X)
  obtain ⟨F, hFd, -, M, -, c, G₁, hc, hG₁, hFeq⟩ := hnb x₁
  let H : X → ℂ := fun y => g (e y) ^ (M + 1) *
    ((e y - w₁) ^ (M + 1) * G₁ y + ∑ k : Fin (M + 1), c k * (e y - w₁) ^ (M - k.val)) ^ n
  let G : X → ℂ := fun y => if y = x₁ then g w₁ ^ (M + 1) * c (Fin.last M) ^ n
    else (T y - T x₁) ^ (M + 1) * F y ^ n
  have hsum0 : ∑ k : Fin (M + 1), c k * (0 : ℂ) ^ (M - k.val) = c (Fin.last M) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
    rw [Finset.sum_eq_zero, zero_add]
    intro k _
    rw [zero_pow (by omega), mul_zero]
  have hGH : ∀ y ∈ N, G y = H y := by
    intro y hy
    by_cases hyx : y = x₁
    · subst hyx
      simp only [G, H, ite_true, ← hw₁, sub_self]
      rw [zero_pow (by omega), zero_mul, zero_add, hsum0]
    · simp only [G, H, hyx, ite_false]
      have hu : e y - w₁ ≠ 0 := sub_ne_zero.2 fun h => hyx (e.injOn hy.1 hx₁e h)
      have hin : (e y - w₁) ^ (M + 1) *
          (G₁ y + ∑ k : Fin (M + 1), c k * ((e y - w₁) ^ (k.val + 1))⁻¹) =
          (e y - w₁) ^ (M + 1) * G₁ y + ∑ k : Fin (M + 1), c k * (e y - w₁) ^ (M - k.val) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.val + 1 ≤ M + 1 := k.2
        rw [mul_left_comm, ← div_eq_mul_inv]
        congr 1
        rw [div_eq_iff (pow_ne_zero _ hu), ← pow_add, show M - k.val + (k.val + 1) = M + 1 by omega]
      rw [hTN y hy, hFeq y hy.1 hyx, ← hw₁, ← hin]
      generalize (G₁ y + ∑ k : Fin (M + 1), c k * ((e y - w₁) ^ (k.val + 1))⁻¹) = Y
      generalize e y - w₁ = u
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n (M + 1)]
      ring
  have hed : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => e y - w₁) N :=
    (mdiffOn_comp_chart hea hNs (differentiableOn_id (s := univ)) (subset_univ _)).sub
      mdifferentiableOn_const
  have hgN : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ e) N :=
    mdiffOn_comp_chart hea hNs hgd (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
  have hHd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H N := by
    refine (hgN.pow (M + 1)).mul (((hed.pow (M + 1)).mul (hG₁.mono hNs)).add ?_ |>.pow n)
    have := MDifferentiableOn.sum (t := Finset.univ) (s := N)
      (f := fun k : Fin (M + 1) => fun y => c k * (e y - w₁) ^ (M - k.val))
      fun k _ => mdifferentiableOn_const.mul (hed.pow _)
    refine this.congr fun x _ => ?_
    simp [Finset.sum_apply]
  have hGd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G Ω := by
    intro x hx
    by_cases hxN : x ∈ N
    · have heq : G =ᶠ[𝓝 x] H := by
        filter_upwards [hNo.mem_nhds hxN] with y hy using hGH y hy
      exact ((hHd x hxN).mdifferentiableAt (hNo.mem_nhds hxN)).congr_of_eventuallyEq
        heq |>.mdifferentiableWithinAt
    · have hxx : x ≠ x₁ := fun h => hxN (h ▸ hx₁N)
      have heq : G =ᶠ[𝓝 x] fun y => (T y - T x₁) ^ (M + 1) * F y ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hxx] with y hy
        simp [G, hy]
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => T y - T x₁) x :=
        ((hTd x hx).mdifferentiableAt (hΩo.mem_nhds hx)).sub mdifferentiableAt_const
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
        (hFd x hxx).mdifferentiableAt (isOpen_ne.mem_nhds hxx)
      exact ((h1.pow (M + 1)).mul (h2.pow n)).congr_of_eventuallyEq heq |>.mdifferentiableWithinAt
  refine ⟨G, hGd, by simp [G, hc, hg0], ?_, ?_⟩
  · have hT12 : T x₂ = T x₁ := by simp only [T, h12]
    simp [G, hne.symm, hT12, zero_pow (Nat.succ_ne_zero M)]
  · -- growth
    set r' := ρ / 2
    have hr' : 0 < r' := by positivity
    have hcb : closedBall w₁ r' ⊆ ball w₁ ρ := closedBall_subset_ball (half_lt_self hρ)
    have hcbt : closedBall w₁ r' ⊆ e.target := fun w hw => (hbU (hcb hw)).1
    set Vc := e.symm '' closedBall w₁ r'
    have hVc : IsCompact Vc :=
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hcbt)
    have hVs : Vc ⊆ N := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨e.map_target (hcbt hw), ?_⟩
      change e (e.symm w) ∈ ball w₁ ρ
      rw [e.right_inv (hcbt hw)]; exact hcb hw
    set Vo := e.symm '' ball w₁ r'
    have hVoo : IsOpen Vo := e.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall).trans hcbt)
    have hx₁Vo : x₁ ∈ Vo := ⟨w₁, mem_ball_self hr', e.left_inv hx₁e⟩
    have hGc : ContinuousOn G Vc := fun x hx =>
      ((hHd x (hVs hx)).mdifferentiableAt (hNo.mem_nhds (hVs hx))).continuousAt.congr
        (by filter_upwards [hNo.mem_nhds (hVs hx)] with y hy using (hGH y hy).symm)
        |>.continuousWithinAt
    obtain ⟨K₁, hK₁⟩ := hVc.exists_bound_of_continuousOn hGc
    have hKc : IsCompact (Voᶜ) := hVoo.isClosed_compl.isCompact
    have hFc : ContinuousOn F (Voᶜ) := fun x hx =>
      ((hFd x (fun h => hx (h ▸ hx₁Vo))).mdifferentiableAt
        (isOpen_ne.mem_nhds fun h => hx (h ▸ hx₁Vo))).continuousAt.continuousWithinAt
    obtain ⟨K₂, hK₂⟩ := hKc.exists_bound_of_continuousOn hFc
    refine ⟨|K₁| + |K₂| ^ n * (1 + ‖T x₁‖) ^ (M + 1), M + 1, fun x hx => ?_⟩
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
      have hG : G x = (T x - T x₁) ^ (M + 1) * F x ^ n := by simp [G, hxx]
      have hsum : ‖T x - T x₁‖ ≤ (1 + ‖T x₁‖) * (1 + ‖T x‖) := by
        have := norm_sub_le (T x) (T x₁)
        nlinarith [norm_nonneg (T x), norm_nonneg (T x₁)]
      calc ‖G x‖ = ‖T x - T x₁‖ ^ (M + 1) * ‖F x‖ ^ n := by rw [hG, norm_mul, norm_pow, norm_pow]
        _ ≤ ((1 + ‖T x₁‖) * (1 + ‖T x‖)) ^ (M + 1) * |K₂| ^ n :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsum _)
              (pow_le_pow_left₀ (norm_nonneg _) hF _) (by positivity) (by positivity)
        _ = |K₂| ^ n * (1 + ‖T x₁‖) ^ (M + 1) * (1 + ‖chart0 (q x)‖) ^ (M + 1) := by
            rw [mul_pow]; ring
        _ ≤ _ := by
          rw [add_mul]
          exact le_add_of_nonneg_left (by positivity)

end Artin

end StableAdams.EtaleHomotopyType

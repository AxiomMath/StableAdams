module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberSymmetricFunction
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModel
import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicSheaf
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.FiberSeparation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Moderate holomorphic functions separate the points of fibres

**`exists_sep_moderate`**: for a finite-fibre covering `p : E → ℂ ∖ S` and `e₁ ≠ e₂` in one fibre there
is `b : E → ℂ`, holomorphic along local sections (`IsHoloCov`) and of moderate growth (`IsModerate`),
with `b e₁ ≠ b e₂`. Proof: pull back the separating function of `exists_sep_fibre` along the compact
model `exists_compact_model`, and divide by `∏_{s ∈ S} (t - s)^L`.
-/

noncomputable section

open Set Topology Filter Metric OnePoint
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Moderate holomorphic functions separate fibre points.** -/
theorem exists_sep_moderate (S : Finset ℂ) {E : Type} [TopologicalSpace E]
    {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)} (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h12 : p e₁ = p e₂) :
    ∃ b : E → ℂ, IsHoloCov p b ∧ IsModerate S p b ∧ b e₁ ≠ b e₂ := by
  classical
  obtain ⟨X, _, _, hT2, hcpt, hman, q, ι, hq, -, -, hι, -, -, hqι, hch⟩ := exists_compact_model S hp hfin
  haveI : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  have hx : ι e₁ ≠ ι e₂ := fun h => hne (hι.injective h)
  have hq12 : q (ι e₁) = q (ι e₂) := by rw [hqι, hqι, h12]
  obtain ⟨G, hGd, hG1, hG2, K, L, hK⟩ := exists_sep_fibre hq hx hq12 (hch e₁)
  let D : ℂ → ℂ := fun t => ∏ s ∈ S, (t - s) ^ L
  have hDne : ∀ t, t ∉ S → D t ≠ 0 := fun t ht => by
    simp only [D]
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ hs))
  let b : E → ℂ := fun e => G (ι e) / D (p e)
  refine ⟨b, ?_, ?_, ?_⟩
  · -- holomorphy along local sections
    intro V sec hVo hsc hps t₁ ht₁
    have hDd : DifferentiableAt ℂ D t₁ := by simp only [D]; fun_prop
    have hD0 : D t₁ ≠ 0 := by
      have : (p (sec t₁) : ℂ) = t₁ := hps t₁ ht₁
      exact hDne t₁ (this ▸ (p (sec t₁)).2)
    set x := ι (sec t₁)
    set ce := chartAt ℂ x
    have hxs : x ∈ ce.source := mem_chart_source ℂ x
    have hΩo : IsOpen (q ⁻¹' range ((↑) : ℂ → RS)) := isOpen_range_coe.preimage hq.continuous
    set W := ce.source ∩ q ⁻¹' range ((↑) : ℂ → RS)
    have hWo : IsOpen W := ce.open_source.inter hΩo
    have hxW : x ∈ W := ⟨hxs, (hch _ x hxs).1⟩
    have hGW : DifferentiableOn ℂ (G ∘ ce.symm) (ce '' W) :=
      (mdiffOn_iff_chart (IsManifold.chart_mem_maximalAtlas x) inter_subset_left).1
        (hGd.mono inter_subset_right)
    have hceW : IsOpen (ce '' W) := ce.isOpen_image_of_subset_source hWo inter_subset_left
    have hcet : ce x = t₁ := by
      rw [(hch _ x hxs).2, hqι]
      change chart0 (((p (sec t₁) : ℂ)) : RS) = t₁
      rw [chart0_coe]; exact hps t₁ ht₁
    have hGt : DifferentiableAt ℂ (G ∘ ce.symm) t₁ :=
      (hGW t₁ ⟨x, hxW, hcet⟩).differentiableAt (hceW.mem_nhds ⟨x, hxW, hcet⟩)
    -- `ι ∘ sec` agrees with `ce.symm` near `t₁`
    have hcont : ContinuousAt (fun t => ι (sec t)) t₁ :=
      hι.continuous.continuousAt.comp (hsc.continuousAt (hVo.mem_nhds ht₁))
    have hev : (fun t => G (ι (sec t))) =ᶠ[𝓝 t₁] G ∘ ce.symm := by
      filter_upwards [hcont.preimage_mem_nhds (ce.open_source.mem_nhds hxs), hVo.mem_nhds ht₁]
        with t ht htV
      have h1 : ce (ι (sec t)) = t := by
        rw [(hch _ _ ht).2, hqι]
        change chart0 (((p (sec t) : ℂ)) : RS) = t
        rw [chart0_coe]; exact hps t htV
      have h2 : ce.symm (ce (ι (sec t))) = ι (sec t) := ce.left_inv ht
      rw [h1] at h2
      simp only [Function.comp_apply, h2]
    have hnum : DifferentiableAt ℂ (fun t => G (ι (sec t))) t₁ := hGt.congr_of_eventuallyEq hev
    have hden : (fun t => D ((p (sec t) : ℂ))) =ᶠ[𝓝 t₁] D := by
      filter_upwards [hVo.mem_nhds ht₁] with t htV
      rw [hps t htV]
    exact ((hnum.div (hDd.congr_of_eventuallyEq hden) (by rw [hps t₁ ht₁]; exact hD0))).differentiableWithinAt
  · -- moderate growth
    refine ⟨K, L, fun e => ?_⟩
    have hpe : (p e : ℂ) ∉ S := (p e).2
    have hmem : ι e ∈ q ⁻¹' range ((↑) : ℂ → RS) := by
      rw [mem_preimage, hqι]; exact mem_range_self _
    have h1 := hK (ι e) hmem
    rw [hqι, chart0_coe] at h1
    simp only [b, norm_div, mwt]
    rw [div_eq_mul_inv]
    have hD : ‖D (p e)‖⁻¹ = ∏ s ∈ S, ‖(p e : ℂ) - s‖⁻¹ ^ L := by
      simp only [D, norm_prod, norm_pow, ← Finset.prod_inv_distrib, inv_pow]
    rw [hD, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · -- separation
    have hd1 : D (p e₁) ≠ 0 := hDne _ (p e₁).2
    simp only [b, hG2, zero_div, ne_eq, div_eq_zero_iff, not_or]
    exact ⟨hG1, hd1⟩

end Artin

end StableAdams.EtaleHomotopyType

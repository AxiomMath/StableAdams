module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberInterpolation
import StableAdams.Topology.Covering.Proper
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Division by `t - t₀` in `B = modAlg S p`

* `exists_loc_sec`, `secAt`: a canonical continuous local section of `p` through each point;
  `sec_agree`: any continuous local section through the same point agrees with it near the base point.
* `divB b t₀ = b / (t - t₀)`, extended across the fibre over `t₀` by the derivative along local sections.
* **`exists_div_of_vanish`**: if `b ∈ B` vanishes on the fibre over `t₀ ∉ S`, then
  `b = (t - t₀) · b'` for some `b' ∈ B`.
-/

noncomputable section

open Set Topology Filter Polynomial Metric

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

/-- A continuous local section of `p` through every point. -/
lemma exists_loc_sec (hp : IsCoveringMap p) (e : E) :
    ∃ (V : Set ℂ) (s : ℂ → E), IsOpen V ∧ (p e : ℂ) ∈ V ∧ ContinuousOn s V ∧
      (∀ t ∈ V, ((p (s t) : ((↑S : Set ℂ)ᶜ : Set ℂ)) : ℂ) = t) ∧ s (p e) = e ∧
      ∀ᶠ y in 𝓝 e, s (p y) = y := by
  classical
  obtain ⟨σ, he, hσ⟩ := hp.isLocalHomeomorph e
  let r : ℂ → ((↑S : Set ℂ)ᶜ : Set ℂ) := fun t => if h : t ∉ S then ⟨t, h⟩ else p e
  have hr : ∀ t (h : t ∉ S), r t = ⟨t, h⟩ := fun t h => dite_eq_left h
  have hrc : ContinuousOn r ((↑S : Set ℂ)ᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.subtype_mk fun t => t.2).congr fun t => ?_
    simp only [domRestrict_apply]
    exact (hr t.1 t.2).symm
  set V : Set ℂ := (↑) '' σ.target
  have hVo : IsOpen V := (isOpen_compl_finset S).isOpenMap_subtype_val _ σ.open_target
  have hVS : V ⊆ ((↑S : Set ℂ)ᶜ) := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hrV : ∀ t ∈ V, r t ∈ σ.target := by
    rintro _ ⟨y, hy, rfl⟩; rw [hr _ y.2]; exact hy
  refine ⟨V, fun t => σ.symm (r t), hVo, ⟨p e, by rw [hσ]; exact σ.map_source he, rfl⟩,
    σ.continuousOn_symm.comp (hrc.mono hVS) hrV, fun t ht => ?_, ?_, ?_⟩
  · show ((p (σ.symm (r t)) : ((↑S : Set ℂ)ᶜ : Set ℂ)) : ℂ) = t
    rw [hσ, σ.right_inv (hrV t ht), hr t (hVS ht)]
  · show σ.symm (r (p e)) = e
    rw [hr _ (p e).2]
    have : (⟨(p e : ℂ), (p e).2⟩ : ((↑S : Set ℂ)ᶜ : Set ℂ)) = σ e := by rw [hσ]
    rw [this, σ.left_inv he]
  · filter_upwards [σ.open_source.mem_nhds he] with y hy
    show σ.symm (r (p y)) = y
    rw [hr _ (p y).2]
    have : (⟨(p y : ℂ), (p y).2⟩ : ((↑S : Set ℂ)ᶜ : Set ℂ)) = σ y := by rw [hσ]
    rw [this, σ.left_inv hy]

variable (hp : IsCoveringMap p)

/-- The canonical local section through `e`. -/
def secAt (e : E) : ℂ → E := (exists_loc_sec hp e).choose_spec.choose

lemma secAt_spec (e : E) :
    ∃ V : Set ℂ, IsOpen V ∧ (p e : ℂ) ∈ V ∧ ContinuousOn (secAt hp e) V ∧
      (∀ t ∈ V, ((p (secAt hp e t) : ((↑S : Set ℂ)ᶜ : Set ℂ)) : ℂ) = t) ∧ secAt hp e (p e) = e ∧
      ∀ᶠ y in 𝓝 e, secAt hp e (p y) = y := by
  exact ⟨_, (exists_loc_sec hp e).choose_spec.choose_spec⟩

include hp in
/-- **Local sections through a common point agree near the base point.** -/
lemma sec_agree {V : Set ℂ} {s : ℂ → E} (hVo : IsOpen V) (hsc : ContinuousOn s V)
    (hps : ∀ t ∈ V, ((p (s t) : ((↑S : Set ℂ)ᶜ : Set ℂ)) : ℂ) = t) {t₀ : ℂ} (ht₀ : t₀ ∈ V) :
    s =ᶠ[𝓝 t₀] secAt hp (s t₀) := by
  obtain ⟨-, -, -, -, -, -, hev⟩ := secAt_spec hp (s t₀)
  have hcont : ContinuousAt s t₀ := hsc.continuousAt (hVo.mem_nhds ht₀)
  filter_upwards [hcont.eventually hev, hVo.mem_nhds ht₀] with t ht htV
  have hpt : ((p (s t) : ((↑S : Set ℂ)ᶜ : Set ℂ)) : ℂ) = t := hps t htV
  rw [← ht, hpt]

/-- `b / (t - t₀)`, extended across the fibre over `t₀`. -/
def divB (b : E → ℂ) (t₀ : ℂ) (e : E) : ℂ :=
  haveI := Classical.propDecidable ((p e : ℂ) = t₀)
  if (p e : ℂ) = t₀ then deriv (b ∘ secAt hp e) t₀ else b e / ((p e : ℂ) - t₀)

include hp in
lemma divB_of_ne {b : E → ℂ} {t₀ : ℂ} {e : E} (h : (p e : ℂ) ≠ t₀) :
    divB hp b t₀ e = b e / ((p e : ℂ) - t₀) := by
  simp [divB, h]

include hp in
lemma divB_of_eq {b : E → ℂ} {t₀ : ℂ} {e : E} (h : (p e : ℂ) = t₀) :
    divB hp b t₀ e = deriv (b ∘ secAt hp e) t₀ := by
  simp [divB, h]

include hp in
lemma isHoloCov_divB {b : E → ℂ} (hb : IsHoloCov p b) {t₀ : ℂ}
    (hz : ∀ e, (p e : ℂ) = t₀ → b e = 0) : IsHoloCov p (divB hp b t₀) := by
  intro V s hVo hsc hps t ht
  have hf : DifferentiableOn ℂ (b ∘ s) V := hb V s hVo hsc hps
  by_cases htt : t = t₀
  · subst htt
    have hx : (p (s t) : ℂ) = t := hps t ht
    have hf0 : (b ∘ s) t = 0 := hz _ hx
    have hds : DifferentiableOn ℂ (dslope (b ∘ s) t) V :=
      (Complex.differentiableOn_dslope (hVo.mem_nhds ht)).2 hf
    have hev : (divB hp b t ∘ s) =ᶠ[𝓝 t] dslope (b ∘ s) t := by
      filter_upwards [hVo.mem_nhds ht] with τ hτ
      by_cases hτt : τ = t
      · subst hτt
        simp only [Function.comp_apply]
        rw [divB_of_eq hp hx, dslope_same]
        exact ((sec_agree hp hVo hsc hps ht).fun_comp b).deriv_eq.symm
      · simp only [Function.comp_apply]
        rw [divB_of_ne hp (by rw [hps τ hτ]; exact hτt), dslope_of_ne _ hτt, slope_def_field,
          hf0, sub_zero, hps τ hτ]
        rfl
    exact ((hds t ht).differentiableAt (hVo.mem_nhds ht)).congr_of_eventuallyEq hev
      |>.differentiableWithinAt
  · have hW : V ∩ {τ | τ ≠ t₀} ∈ 𝓝 t := inter_mem (hVo.mem_nhds ht) (isOpen_ne.mem_nhds htt)
    have hev : (divB hp b t₀ ∘ s) =ᶠ[𝓝 t] fun τ => (b ∘ s) τ / (τ - t₀) := by
      filter_upwards [hW] with τ hτ
      simp only [Function.comp_apply]
      rw [divB_of_ne hp (by rw [hps τ hτ.1]; exact hτ.2), hps τ hτ.1]
    have hd : DifferentiableAt ℂ (fun τ => (b ∘ s) τ / (τ - t₀)) t :=
      ((hf t ht).differentiableAt (hVo.mem_nhds ht)).div (differentiableAt_id.sub_const t₀)
        (sub_ne_zero.2 htt)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

include hp in
lemma eq_mul_divB {b : E → ℂ} {t₀ : ℂ} (hz : ∀ e, (p e : ℂ) = t₀ → b e = 0) (e : E) :
    b e = ((p e : ℂ) - t₀) * divB hp b t₀ e := by
  by_cases h : (p e : ℂ) = t₀
  · rw [hz e h, h, sub_self, zero_mul]
  · rw [divB_of_ne hp h, mul_div_cancel₀ _ (sub_ne_zero.2 h)]

variable (hfin : ∀ y, (p ⁻¹' {y}).Finite)

include hfin in
lemma isMod_divB {b : modAlg S p} {t₀ : ℂ} (ht₀ : t₀ ∉ S)
    (hz : ∀ e, (p e : ℂ) = t₀ → (b : E → ℂ) e = 0) : IsMod S p (divB hp (b : E → ℂ) t₀) := by
  obtain ⟨C, N, hC⟩ := b.2.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_compl_finset S) t₀ ht₀
  set r' := r / 2
  have hr' : 0 < r' := by positivity
  have hcb : closedBall t₀ r' ⊆ ((↑S : Set ℂ)ᶜ) := (closedBall_subset_ball (half_lt_self hr)).trans hball
  set K' : Set ((↑S : Set ℂ)ᶜ : Set ℂ) := (↑) ⁻¹' closedBall t₀ r'
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff]
    have : ((↑) : ((↑S : Set ℂ)ᶜ : Set ℂ) → ℂ) '' K' = closedBall t₀ r' := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz; exact ⟨⟨z, hcb hz⟩, hz, rfl⟩
    rw [this]; exact isCompact_closedBall _ _
  have hK : IsCompact (p ⁻¹' K') := (hp.isProperMap_of_finite hfin).isCompact_preimage hK'
  have hdc : Continuous (divB hp (b : E → ℂ) t₀) :=
    continuous_of_isHoloCov hp (isHoloCov_divB hp b.2.1 hz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdc.continuousOn
  refine ⟨|M| + |C| / r', N, fun e => ?_⟩
  have hv1 := one_le_vwt S N (p e)
  by_cases he : ‖(p e : ℂ) - t₀‖ ≤ r'
  · have := hM e (by simp only [K', mem_preimage, mem_closedBall, dist_eq_norm]; exact he)
    calc ‖divB hp (b : E → ℂ) t₀ e‖ ≤ |M| := this.trans (le_abs_self _)
      _ ≤ |M| * vwt S N (p e) := le_mul_of_one_le_right (abs_nonneg _) hv1
      _ ≤ (|M| + |C| / r') * vwt S N (p e) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  · push Not at he
    have hne : (p e : ℂ) ≠ t₀ := fun h => by rw [h, sub_self, norm_zero] at he; linarith
    rw [divB_of_ne hp hne, norm_div]
    calc ‖(b : E → ℂ) e‖ / ‖(p e : ℂ) - t₀‖ ≤ (|C| * vwt S N (p e)) / r' := by
          refine div_le_div₀ (by positivity) ((hC e).trans ?_) hr' he.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (vwt_nonneg _ _ _)
      _ = |C| / r' * vwt S N (p e) := by ring
      _ ≤ (|M| + |C| / r') * vwt S N (p e) := by
          gcongr; exact le_add_of_nonneg_left (abs_nonneg _)

include hp hfin in
/-- **Division by `t - t₀`** of elements vanishing on the fibre over `t₀`. -/
theorem exists_div_of_vanish (b : modAlg S p) {t₀ : ℂ} (ht₀ : t₀ ∉ S)
    (hz : ∀ e, (p e : ℂ) = t₀ → (b : E → ℂ) e = 0) :
    ∃ b' : modAlg S p, b = (coordB S p - algebraMap ℂ (modAlg S p) t₀) * b' := by
  refine ⟨⟨divB hp (b : E → ℂ) t₀, isHoloCov_divB hp b.2.1 hz, isMod_divB hp hfin ht₀ hz⟩, ?_⟩
  apply Subtype.ext
  funext e
  rw [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_sub, Pi.sub_apply, Subalgebra.coe_algebraMap]
  exact eq_mul_divB hp hz e

end Artin

end StableAdams.EtaleHomotopyType

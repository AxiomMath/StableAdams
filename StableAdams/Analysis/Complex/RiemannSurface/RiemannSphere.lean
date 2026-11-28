module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Riemann sphere as a compact complex manifold

* `RS = OnePoint ℂ`, with the inversion homeomorphism `rsInvH` (`∞ ↔ 0`, `z ↦ z⁻¹`);
* the charts `chart0` (inverse of `ℂ ↪ RS`, source `RS ∖ {∞}`) and `chartI = chart0 ∘ inversion`
  (source `RS ∖ {0}`), with transition `z ↦ z⁻¹`;
* `ChartedSpace ℂ RS` and **`IsManifold 𝓘(ℂ) ω RS`**; `RS` is compact and Hausdorff.
-/

noncomputable section

open Set Filter Topology OnePoint
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **The Riemann sphere.** -/
abbrev RS : Type := OnePoint ℂ

/-- Inversion on the Riemann sphere. -/
def rsInv (x : RS) : RS := Option.elim x ((0 : ℂ) : RS) fun z => if z = 0 then (OnePoint.infty : RS) else ((z⁻¹ : ℂ) : RS)

@[simp] lemma rsInv_infty : rsInv (OnePoint.infty : RS) = ((0 : ℂ) : RS) := rfl

lemma rsInv_coe (z : ℂ) : rsInv (z : RS) = if z = 0 then (OnePoint.infty : RS) else ((z⁻¹ : ℂ) : RS) := rfl

@[simp] lemma rsInv_zero : rsInv ((0 : ℂ) : RS) = (OnePoint.infty : RS) := by simp [rsInv_coe]

lemma rsInv_coe_of_ne {z : ℂ} (hz : z ≠ 0) : rsInv (z : RS) = ((z⁻¹ : ℂ) : RS) := by
  simp [rsInv_coe, hz]

lemma rsInv_rsInv (x : RS) : rsInv (rsInv x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [rsInv_coe_of_ne hz, rsInv_coe_of_ne (inv_ne_zero hz), inv_inv]

lemma tendsto_coe_inv_infty : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : RS)) (𝓝[≠] 0) (𝓝 (OnePoint.infty : RS)) := by
  have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  exact tendsto_coe_infty.comp h1

lemma continuous_rsInv : Continuous rsInv := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : RS)) (coclosedCompact ℂ) (𝓝 ((0 : ℂ) : RS)) := by
      have : Tendsto (fun z : ℂ => z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      exact (continuous_coe.tendsto 0).comp this
    refine h1.congr' ?_
    have hne : ∀ᶠ z in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [hne] with z hz
    rw [rsInv_coe_of_ne hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      change Tendsto (fun x : ℂ => rsInv x) (𝓝 0) (𝓝 (rsInv ((0 : ℂ) : RS)))
      rw [rsInv_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨tendsto_coe_inv_infty.congr' ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [rsInv_coe_of_ne hx]
      · rw [tendsto_pure_left]
        intro s hs
        simpa using mem_of_mem_nhds hs
    · have hc : ContinuousAt (fun x : ℂ => ((x⁻¹ : ℂ) : RS)) z :=
        continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine hc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      rw [rsInv_coe_of_ne hx]

/-- **Inversion of the Riemann sphere** as a homeomorphism. -/
def rsInvH : RS ≃ₜ RS where
  toFun := rsInv
  invFun := rsInv
  left_inv := rsInv_rsInv
  right_inv := rsInv_rsInv
  continuous_toFun := continuous_rsInv
  continuous_invFun := continuous_rsInv

/-- The finite chart: the inverse of `ℂ ↪ RS`. -/
def chart0 : OpenPartialHomeomorph RS ℂ :=
  (isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → RS)).symm

lemma chart0_source : chart0.source = range ((↑) : ℂ → RS) := by
  simp [chart0]

lemma chart0_target : chart0.target = univ := by simp [chart0]

lemma chart0_symm_apply (z : ℂ) : chart0.symm z = (z : RS) := rfl

lemma chart0_coe (z : ℂ) : chart0 (z : RS) = z := by
  have h : (z : RS) ∈ chart0.source := by rw [chart0_source]; exact mem_range_self z
  have := chart0.right_inv (x := z) (by rw [chart0_target]; trivial)
  rw [chart0_symm_apply] at this
  exact this

/-- The chart at infinity: `chart0 ∘ inversion`. -/
def chartI : OpenPartialHomeomorph RS ℂ := rsInvH.toOpenPartialHomeomorph.trans chart0

lemma mem_chartI_source {x : RS} : x ∈ chartI.source ↔ x ≠ ((0 : ℂ) : RS) := by
  simp only [chartI, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter, mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, chart0_source]
  change rsInv x ∈ range ((↑) : ℂ → RS) ↔ _
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · simp [rsInv_coe_of_ne hz, hz]

lemma chartI_target : chartI.target = univ := by
  simp [chartI, OpenPartialHomeomorph.trans_target, chart0_target]

lemma chartI_apply (x : RS) : chartI x = chart0 (rsInv x) := rfl

lemma chartI_coe {z : ℂ} (hz : z ≠ 0) : chartI (z : RS) = z⁻¹ := by
  rw [chartI_apply, rsInv_coe_of_ne hz, chart0_coe]

lemma chartI_symm_apply (w : ℂ) : chartI.symm w = rsInv (w : RS) := rfl

instance chartedSpaceRS : ChartedSpace ℂ RS where
  atlas := {chart0, chartI}
  chartAt x := haveI := Classical.propDecidable (x = (OnePoint.infty : RS))
    if x = (OnePoint.infty : RS) then chartI else chart0
  mem_chart_source x := by
    by_cases hx : x = (OnePoint.infty : RS)
    · subst hx; simp only [ite_true]; rw [mem_chartI_source]; exact (coe_ne_infty 0).symm
    · simp only [hx, ite_false]; rw [chart0_source]
      exact (ne_infty_iff_exists.1 hx).imp fun z h => h
  chart_mem_atlas x := by
    by_cases hx : x = (OnePoint.infty : RS)
    · simp only [hx, ite_true]; exact Or.inr rfl
    · simp only [hx, ite_false]; exact Or.inl rfl

lemma trans_eq_inv_00 {z : ℂ} (hz : z ∈ (chart0.symm.trans chart0).source) :
    (chart0.symm.trans chart0) z = z := by
  simp [chart0_symm_apply, chart0_coe]

lemma trans_eq_inv_0I {z : ℂ} (hz : z ∈ (chart0.symm.trans chartI).source) :
    (chart0.symm.trans chartI) z = z⁻¹ := by
  have hz' : (z : RS) ∈ chartI.source := hz.2
  rw [mem_chartI_source] at hz'
  have hz0 : z ≠ 0 := fun h => hz' (by rw [h])
  simp [chart0_symm_apply, chartI_coe hz0]

lemma source_0I : (chart0.symm.trans chartI).source = {z : ℂ | z ≠ 0} := by
  ext z
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chart0_target,
    univ_inter, mem_preimage, chart0_symm_apply, mem_chartI_source, mem_ofPred_eq, ne_eq]
  exact ⟨fun h hz => h (by rw [hz]), fun h hz => h (coe_injective hz)⟩

lemma source_I0 : (chartI.symm.trans chart0).source = {w : ℂ | w ≠ 0} := by
  ext w
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chartI_target,
    univ_inter, mem_preimage, chartI_symm_apply, chart0_source, mem_ofPred_eq, ne_eq]
  by_cases hw : w = 0
  · subst hw; simp
  · simp [rsInv_coe_of_ne hw, hw]

lemma trans_eq_inv_I0 {w : ℂ} (hw : w ∈ (chartI.symm.trans chart0).source) :
    (chartI.symm.trans chart0) w = w⁻¹ := by
  rw [source_I0] at hw
  simp [chartI_symm_apply, rsInv_coe_of_ne hw, chart0_coe]

lemma trans_eq_II {w : ℂ} (hw : w ∈ (chartI.symm.trans chartI).source) :
    (chartI.symm.trans chartI) w = w := by
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  exact chartI.right_inv (by rw [chartI_target]; trivial)

lemma diffOn_trans (e e' : OpenPartialHomeomorph RS ℂ) (he : e ∈ ({chart0, chartI} : Set _))
    (he' : e' ∈ ({chart0, chartI} : Set _)) :
    DifferentiableOn ℂ (e.symm.trans e') (e.symm.trans e').source := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact differentiableOn_id.congr fun z hz => trans_eq_inv_00 hz
  · refine DifferentiableOn.congr (f := fun z : ℂ => z⁻¹) ?_ fun z hz => trans_eq_inv_0I hz
    intro z hz
    rw [source_0I] at hz
    exact (differentiableAt_inv hz).differentiableWithinAt
  · refine DifferentiableOn.congr (f := fun z : ℂ => z⁻¹) ?_ fun z hz => trans_eq_inv_I0 hz
    intro z hz
    rw [source_I0] at hz
    exact (differentiableAt_inv hz).differentiableWithinAt
  · exact differentiableOn_id.congr fun z hz => trans_eq_II hz

/-- **The Riemann sphere is a one-dimensional complex manifold.** -/
instance isManifold_RS : IsManifold 𝓘(ℂ) ω RS := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  exact (diffOn_trans e e' he he').contDiffOn (OpenPartialHomeomorph.open_source _)

instance t2Space_RS : T2Space RS := inferInstance

end Artin

end StableAdams.EtaleHomotopyType

module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.BranchedExtensionManifold
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicTransition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Holomorphic disc charts around finite sets, and compact branched extensions

* `mem_maximalAtlas_of_diff`: a chart whose transitions with the atlas are holomorphic both ways lies
  in the maximal atlas;
* `dmap b r z = (chartAt b).symm (chartAt b b + r z)` and `isOpenEmbedding_dmap`;
* **`exists_holoDiscCharts`**: every finite subset of a Hausdorff one-dimensional complex manifold
  carries holomorphic disc charts (`DiscCharts` with `HoloDiscCharts`), as used by the global
  branched extension.
-/

noncomputable section

open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **Membership in the maximal atlas from holomorphic transitions.** -/
lemma mem_maximalAtlas_of_diff [IsManifold 𝓘(ℂ) ω Y] (e : OpenPartialHomeomorph Y ℂ)
    (h : ∀ e' ∈ atlas ℂ Y, DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source ∧
      DifferentiableOn ℂ (e'.symm ≫ₕ e) (e'.symm ≫ₕ e).source) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := by
  show e ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas Y
  rw [mem_maximalAtlas_iff]
  intro e' he'
  obtain ⟨h1, h2⟩ := h e' he'
  have hs1 : (e.symm ≫ₕ e').symm = e'.symm ≫ₕ e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hs2 : (e'.symm ≫ₕ e).symm = e.symm ≫ₕ e' := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  refine ⟨mem_groupoid_of_differentiableOn _ h1 ?_, mem_groupoid_of_differentiableOn _ h2 ?_⟩
  · rw [← OpenPartialHomeomorph.symm_source, hs1]; exact h2
  · rw [← OpenPartialHomeomorph.symm_source, hs2]; exact h1

/-- A chart disc of radius `r` around `b`, in the chart at `b`. -/
def dmap (b : Y) (r : ℝ) (z : Dd) : Y := (chartAt ℂ b).symm (chartAt ℂ b b + r * z.1)

lemma affine_mem_ball {c : ℂ} {r : ℝ} (hr : 0 < r) (z : Dd) : c + r * z.1 ∈ ball c r := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr z.2

lemma isOpen_Dd_set : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const

lemma isOpenEmbedding_dmap (b : Y) {r : ℝ} (hr : 0 < r) (hT : ball (chartAt ℂ b b) r ⊆ (chartAt ℂ b).target) :
    IsOpenEmbedding (dmap b r) := by
  set e := chartAt ℂ b
  set c := e b
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) hr0).trans (Homeomorph.addLeft c)
  have hA : ∀ w, A w = c + r * w := fun w => rfl
  have hAm : ∀ z : Dd, A z.1 ∈ e.target := fun z => hT (by rw [hA]; exact affine_mem_ball hr z)
  have hcont : Continuous (dmap b r) :=
    e.continuousOn_symm.comp_continuous (A.continuous.comp continuous_subtype_val) hAm
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_
  · intro z₁ z₂ h
    have h' := congrArg e h
    have e1 : e (dmap b r z₁) = c + r * z₁.1 := e.right_inv (hAm z₁)
    have e2 : e (dmap b r z₂) = c + r * z₂.1 := e.right_inv (hAm z₂)
    rw [e1, e2] at h'
    have : (r : ℂ) * z₁.1 = r * z₂.1 := add_left_cancel h'
    exact Subtype.ext (mul_left_cancel₀ hr0 this)
  · intro V hV
    have h1 : IsOpen (((↑) : Dd → ℂ) '' V) := isOpen_Dd_set.isOpenEmbedding_subtypeVal.isOpenMap V hV
    have h2 : IsOpen (A '' (((↑) : Dd → ℂ) '' V)) := A.isOpenMap _ h1
    have h3 : dmap b r '' V = e.symm '' (A '' (((↑) : Dd → ℂ) '' V)) := by
      rw [image_image, image_image]; rfl
    rw [h3]
    refine e.symm.isOpen_image_of_subset_source h2 ?_
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact hAm z

lemma dmap_mem_source (b : Y) {r : ℝ} (hr : 0 < r) (hT : ball (chartAt ℂ b b) r ⊆ (chartAt ℂ b).target)
    (z : Dd) : dmap b r z ∈ (chartAt ℂ b).source :=
  (chartAt ℂ b).map_target (hT (affine_mem_ball hr z))

lemma chart_dmap (b : Y) {r : ℝ} (hr : 0 < r) (hT : ball (chartAt ℂ b b) r ⊆ (chartAt ℂ b).target)
    (z : Dd) : chartAt ℂ b (dmap b r z) = chartAt ℂ b b + r * z.1 :=
  (chartAt ℂ b).right_inv (hT (affine_mem_ball hr z))

lemma exists_disc_radius (b : Y) (U : Set Y) (hU : IsOpen U) (hb : b ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball (chartAt ℂ b b) r ⊆ (chartAt ℂ b).target ∧
      (chartAt ℂ b).symm '' ball (chartAt ℂ b b) r ⊆ U := by
  set e := chartAt ℂ b
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hmem : e b ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source (mem_chart_source ℂ b), by
      simp only [mem_preimage, e.left_inv (mem_chart_source ℂ b)]; exact hb⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW _ hmem
  exact ⟨r, hr, fun w hw => (hball hw).1, by rintro _ ⟨w, hw, rfl⟩; exact (hball hw).2⟩

variable [T2Space Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Holomorphic disc charts exist around every finite set.** -/
theorem exists_holoDiscCharts (B : Set Y) (hB : B.Finite) : ∃ C : DiscCharts B, HoloDiscCharts C := by
  classical
  obtain ⟨U, hU, hdisj⟩ := hB.t2_separation
  let U' : Y → Set Y := fun b => U b ∩ (B \ {b})ᶜ
  have hU'o : ∀ b, IsOpen (U' b) := fun b =>
    (hU b).2.inter ((hB.sdiff (t := {b})).isClosed.isOpen_compl)
  have hbU' : ∀ b, b ∈ U' b := fun b => ⟨(hU b).1, fun h => h.2 rfl⟩
  choose r hr hT hsub using fun b : B => exists_disc_radius (b : Y) (U' b) (hU'o b) (hbU' b)
  have hrange : ∀ b : B, range (dmap (b : Y) (r b)) ⊆ U' b := by
    rintro b _ ⟨z, rfl⟩
    exact hsub b ⟨_, affine_mem_ball (hr b) z, rfl⟩
  let C : DiscCharts B :=
    { φ := fun b => dmap (b : Y) (r b)
      emb := fun b => isOpenEmbedding_dmap (b : Y) (hr b) (hT b)
      cen := fun b => by
        change (chartAt ℂ (b : Y)).symm (chartAt ℂ (b : Y) b + r b * 0) = b
        rw [mul_zero, add_zero, (chartAt ℂ (b : Y)).left_inv (mem_chart_source ℂ _)]
      disj := fun b b' hbb' => by
        have hne : (b : Y) ≠ b' := fun h => hbb' (Subtype.ext h)
        exact (hdisj b.2 b'.2 hne).mono ((hrange b).trans inter_subset_left)
          ((hrange b').trans inter_subset_left)
      punc := fun b z hz => by
        have h1 : dmap (b : Y) (r b) z ∈ U' b := hrange b ⟨z, rfl⟩
        have h2 : dmap (b : Y) (r b) z = b := by
          by_contra hne
          exact h1.2 ⟨hz, hne⟩
        have h3 := congrArg (chartAt ℂ (b : Y)) h2
        rw [chart_dmap _ (hr b) (hT b)] at h3
        have h4 : (r b : ℂ) * z.1 = 0 := by linear_combination h3
        have hr0 : (r b : ℂ) ≠ 0 := by exact_mod_cast (hr b).ne'
        exact Subtype.ext ((mul_eq_zero.1 h4).resolve_left hr0) }
  refine ⟨C, fun b => ?_⟩
  set e := chartAt ℂ (b : Y)
  set c := e b
  have hsrc : ∀ x ∈ (discChart C b).source, ∃ z : Dd, x = dmap (b : Y) (r b) z := by
    intro x hx
    have hx' : x ∈ ((C.emb b).toOpenPartialHomeomorph (C.φ b)).symm.source := hx.1
    rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hx'
    obtain ⟨z, rfl⟩ := hx'
    exact ⟨z, rfl⟩
  have hval : ∀ z : Dd, discChart C b (dmap (b : Y) (r b) z) = z.1 := by
    intro z
    have h1 : (discChart C b).symm z.1 = dmap (b : Y) (r b) z := by
      rw [discChart_symm_apply C b z.2]
    have h2 : z.1 ∈ (discChart C b).target := by rw [discChart_target]; exact z.2
    rw [← h1, (discChart C b).right_inv h2]
  have hr0 : (r b : ℂ) ≠ 0 := by exact_mod_cast (hr b).ne'
  apply mem_maximalAtlas_of_diff
  intro e' he'
  have hT1 : e.symm ≫ₕ e' ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ (b : Y)) he'
  have hT2 : e'.symm ≫ₕ e ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).compatible he' (chart_mem_atlas ℂ (b : Y))
  have hsymm : ∀ u (hu : ‖u‖ < 1), (discChart C b).symm u = e.symm (c + r b * u) := by
    intro u hu
    rw [discChart_symm_apply C b hu]
    rfl
  refine ⟨?_, ?_⟩
  · -- `u ↦ (e.symm ≫ e') (c + r u)`
    have hd := differentiableOn_of_mem_groupoid hT1
    have hA : DifferentiableOn ℂ (fun u : ℂ => c + r b * u) univ := by fun_prop
    have hS : ∀ u ∈ ((discChart C b).symm ≫ₕ e').source,
        ‖u‖ < 1 ∧ (discChart C b).symm u ∈ e'.source := by
      intro u hu
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        discChart_target] at hu
      exact ⟨hu.1, hu.2⟩
    refine (hd.comp (hA.mono (subset_univ _)) ?_).congr ?_
    · intro u hu
      obtain ⟨hu1, hu2⟩ := hS u hu
      rw [hsymm u hu1] at hu2
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨hT b (affine_mem_ball (hr b) ⟨u, hu1⟩), hu2⟩
    · intro u hu
      obtain ⟨hu1, -⟩ := hS u hu
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [hsymm u hu1]
  · -- `w ↦ ((e'.symm ≫ e) w - c) / r`
    have hd := differentiableOn_of_mem_groupoid hT2
    have hA : DifferentiableOn ℂ (fun v : ℂ => (v - c) / r b) univ := by fun_prop
    have hS : ∀ w ∈ (e'.symm ≫ₕ discChart C b).source,
        w ∈ e'.target ∧ ∃ z : Dd, e'.symm w = dmap (b : Y) (r b) z := by
      intro w hw
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
      exact ⟨hw.1, hsrc _ hw.2⟩
    refine ((hA.mono (subset_univ _)).comp hd (mapsTo_univ _ _) |>.mono ?_).congr ?_
    · intro w hw
      obtain ⟨hw1, z, hz⟩ := hS w hw
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨hw1, ?_⟩
      rw [mem_preimage, hz]
      exact dmap_mem_source (b : Y) (hr b) (hT b) z
    · intro w hw
      obtain ⟨-, z, hz⟩ := hS w hw
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [hz, hval, chart_dmap _ (hr b) (hT b)]
      field_simp
      ring

end Artin

end StableAdams.EtaleHomotopyType

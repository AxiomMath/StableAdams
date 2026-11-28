module

public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Global uniqueness of unibranch fillings

Let `πP : P → Y` and `πQ : Q → Y` be proper maps from Hausdorff regular spaces, and `B ⊆ Y`. Let
`ιP : E → P` and `ιQ : E → Q` be open dense embeddings onto `πP⁻¹(Y ∖ B)` and `πQ⁻¹(Y ∖ B)`, compatible over
`Y`. Assume the fibres over `B` are finite and both spaces are **unibranch** over `B`: every point over
`B` has arbitrarily small neighbourhoods whose part in `E` is preconnected.

**`exists_homeomorph_of_unibranch`**: there is a homeomorphism `h : P ≃ₜ Q` with `h ∘ ιP = ιQ` and
`πQ ∘ h = πP`. The map is the continuous extension of `ιQ` along `ιP` (`IsDenseInducing.extend`).
Near a point `x` over `b ∈ B`, a small preconnected punctured neighbourhood is carried into a
neighbourhood of exactly one point of the finite fibre `πQ⁻¹(b)`, by properness.

This is the topological input identifying a covering of a unibranch space with a branched filling. It
needs no analytic structure.
-/

open Set Filter Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section fill

variable {Y P Q E : Type*} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace E] [T2Space Y] [T2Space Q] {B : Set Y}
  {πP : P → Y} {πQ : Q → Y} {ιP : E → P} {ιQ : E → Q}

/-- The key step: a small preconnected punctured neighbourhood lands near one fibre point. -/
lemma exists_nhd_image_sub (hπQ : IsProperMap πQ) (hιP : IsOpenEmbedding ιP)
    (hιQ : IsOpenEmbedding ιQ) (hdP : Dense (range ιP)) (hcomm : ∀ e, πP (ιP e) = πQ (ιQ e))
    (hπP : Continuous πP) {x : P} {U₀ : Set P} (hU₀ : U₀ ∈ 𝓝 x)
    (hub : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ range ιP))
    {F : Set Q} (hF : F = πQ ⁻¹' {πP x}) (O : Q → Set Q) (hO : ∀ y ∈ F, y ∈ O y ∧ IsOpen (O y))
    (hdisj : F.PairwiseDisjoint O) (hFfin : F.Finite) :
    ∃ V ∈ 𝓝 x, V ⊆ U₀ ∧ ∃ y ∈ F, (ιQ '' (ιP ⁻¹' V)).Nonempty ∧ ιQ '' (ιP ⁻¹' V) ⊆ O y := by
  classical
  set Uu := ⋃ y ∈ F, O y
  have hUu : IsOpen Uu := isOpen_biUnion fun y hy => (hO y hy).2
  have hK : IsClosed (πQ '' Uuᶜ) := hπQ.isClosedMap _ hUu.isClosed_compl
  have hb : πP x ∉ πQ '' Uuᶜ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (mem_biUnion (show y ∈ F by rw [hF]; exact hyx) (hO y (by rw [hF]; exact hyx)).1)
  set N := (πQ '' Uuᶜ)ᶜ
  have hN : IsOpen N := hK.isOpen_compl
  have hNx : πP ⁻¹' N ∈ 𝓝 x := hπP.continuousAt.preimage_mem_nhds (hN.mem_nhds hb)
  obtain ⟨V, hV, hVU, hVc⟩ := hub _ (inter_mem hU₀ hNx)
  set T := ιQ '' (ιP ⁻¹' V)
  have hTsub : T ⊆ Uu := by
    rintro _ ⟨e, he, rfl⟩
    by_contra hnot
    have hN' := (hVU he).2
    simp only [mem_preimage, hcomm] at hN'
    exact hN' ⟨ιQ e, hnot, rfl⟩
  have hpre : IsPreconnected (ιP ⁻¹' V) := by
    rw [← hιP.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
    exact hVc
  have hTc : IsPreconnected T := hpre.image _ hιQ.continuous.continuousOn
  have hTne : T.Nonempty := by
    obtain ⟨_, hz, e, rfl⟩ := hdP.inter_open_nonempty (interior V) isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.2 hV⟩
    exact ⟨ιQ e, e, show ιP e ∈ V from interior_subset hz, rfl⟩
  obtain ⟨_, ⟨e₁, he₁, rfl⟩⟩ := hTne
  obtain ⟨y₁, hy₁F, hy₁⟩ := mem_iUnion₂.1 (hTsub ⟨e₁, he₁, rfl⟩)
  refine ⟨V, hV, hVU.trans inter_subset_left, y₁, hy₁F, ⟨ιQ e₁, e₁, he₁, rfl⟩, ?_⟩
  set W := ⋃ y ∈ F \ {y₁}, O y
  have hW : IsOpen W := isOpen_biUnion fun y hy => (hO y hy.1).2
  have hdW : Disjoint (O y₁) W := by
    rw [Set.disjoint_iUnion₂_right]
    intro y hy
    exact hdisj hy₁F hy.1 (Ne.symm hy.2)
  refine hTc.subset_left_of_subset_union (hO y₁ hy₁F).2 hW hdW ?_
    (⟨ιQ e₁, ⟨e₁, he₁, rfl⟩, hy₁⟩ : (T ∩ O y₁).Nonempty)
  intro z hz
  obtain ⟨y, hyF, hyz⟩ := mem_iUnion₂.1 (hTsub hz)
  by_cases hyy : y = y₁
  · left; rw [← hyy]; exact hyz
  · right; exact mem_iUnion₂.2 ⟨y, ⟨hyF, hyy⟩, hyz⟩

/-- **Limits at points over `B`.** -/
lemma exists_tendsto_of_unibranch (hπQ : IsProperMap πQ) (hιP : IsOpenEmbedding ιP)
    (hιQ : IsOpenEmbedding ιQ) (hdP : Dense (range ιP)) (hcomm : ∀ e, πP (ιP e) = πQ (ιQ e))
    (hπP : Continuous πP) {x : P} (hfQ : (πQ ⁻¹' {πP x}).Finite)
    (hub : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ range ιP)) :
    ∃ y, πQ y = πP x ∧ Tendsto ιQ (comap ιP (𝓝 x)) (𝓝 y) := by
  classical
  set F := πQ ⁻¹' {πP x}
  obtain ⟨O, hO, hdisj⟩ := hfQ.t2_separation
  obtain ⟨V₀, hV₀, -, y, hyF, -, hT₀⟩ := exists_nhd_image_sub hπQ hιP hιQ hdP hcomm hπP
    univ_mem hub rfl O (fun y _ => hO y) hdisj hfQ
  refine ⟨y, hyF, ?_⟩
  intro W hW
  obtain ⟨Oo, hOoW, hOo, hyOo⟩ := mem_nhds_iff.1 hW
  let O' : Q → Set Q := fun z => if z = y then O z ∩ Oo else O z
  have hO' : ∀ z ∈ F, z ∈ O' z ∧ IsOpen (O' z) := by
    intro z _
    by_cases hz : z = y
    · subst hz; simp only [O', ite_true]; exact ⟨⟨(hO z).1, hyOo⟩, (hO z).2.inter hOo⟩
    · simp only [O', hz, ite_false]; exact hO z
  have hO'sub : ∀ z, O' z ⊆ O z := by
    intro z
    by_cases hz : z = y
    · simp only [O', hz, ite_true]; exact inter_subset_left
    · simp only [O', hz, ite_false]; exact le_rfl
  have hdisj' : F.PairwiseDisjoint O' := fun a ha b hb hab =>
    (hdisj ha hb hab).mono (hO'sub a) (hO'sub b)
  obtain ⟨V₁, hV₁, hV₁₀, y', hy'F, hT₁ne, hT₁⟩ := exists_nhd_image_sub hπQ hιP hιQ hdP hcomm hπP
    hV₀ hub rfl O' hO' hdisj' hfQ
  have hsub₁ : ιQ '' (ιP ⁻¹' V₁) ⊆ ιQ '' (ιP ⁻¹' V₀) := image_mono (preimage_mono hV₁₀)
  have hyy : y' = y := by
    by_contra hne
    obtain ⟨z, hz⟩ := hT₁ne
    have h1 : z ∈ O y' := hO'sub y' (hT₁ hz)
    have h2 : z ∈ O y := hT₀ (hsub₁ hz)
    exact Set.disjoint_left.1 (hdisj hy'F hyF hne) h1 h2
  subst hyy
  refine mem_comap.2 ⟨V₁, hV₁, fun e he => hOoW ?_⟩
  have := hT₁ ⟨e, he, rfl⟩
  simp only [O', ite_true] at this
  exact this.2

/-- Limits of `ιQ` along `ιP` exist everywhere. -/
lemma exists_tendsto_all (hπP : IsProperMap πP) (hπQ : IsProperMap πQ) (hιP : IsOpenEmbedding ιP)
    (hιQ : IsOpenEmbedding ιQ) (hrP : range ιP = πP ⁻¹' Bᶜ) (hdP : Dense (range ιP))
    (hcomm : ∀ e, πP (ιP e) = πQ (ιQ e)) (hfQ : ∀ b ∈ B, (πQ ⁻¹' {b}).Finite)
    (hubP : ∀ x, πP x ∈ B → ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ range ιP)) (x : P) :
    ∃ y, Tendsto ιQ (comap ιP (𝓝 x)) (𝓝 y) := by
  by_cases hx : πP x ∈ B
  · obtain ⟨y, -, hy⟩ := exists_tendsto_of_unibranch hπQ hιP hιQ hdP hcomm
      hπP.continuous (hfQ _ hx) (hubP x hx)
    exact ⟨y, hy⟩
  · have hxr : x ∈ range ιP := by rw [hrP]; exact hx
    obtain ⟨e, rfl⟩ := hxr
    refine ⟨ιQ e, ?_⟩
    rw [← hιP.isInducing.nhds_eq_comap]
    exact hιQ.continuous.tendsto e

/-- **Global uniqueness of unibranch fillings.** -/
theorem exists_homeomorph_of_unibranch [T2Space P] [RegularSpace P] [RegularSpace Q]
    (hπP : IsProperMap πP) (hπQ : IsProperMap πQ) (hιP : IsOpenEmbedding ιP)
    (hιQ : IsOpenEmbedding ιQ) (hrP : range ιP = πP ⁻¹' Bᶜ) (hrQ : range ιQ = πQ ⁻¹' Bᶜ)
    (hdP : Dense (range ιP)) (hdQ : Dense (range ιQ)) (hcomm : ∀ e, πP (ιP e) = πQ (ιQ e))
    (hfP : ∀ b ∈ B, (πP ⁻¹' {b}).Finite) (hfQ : ∀ b ∈ B, (πQ ⁻¹' {b}).Finite)
    (hubP : ∀ x, πP x ∈ B → ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ range ιP))
    (hubQ : ∀ x, πQ x ∈ B → ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ range ιQ)) :
    ∃ h : P ≃ₜ Q, (∀ e, h (ιP e) = ιQ e) ∧ ∀ x, πQ (h x) = πP x := by
  have diP : IsDenseInducing ιP := ⟨hιP.isInducing, hdP⟩
  have diQ : IsDenseInducing ιQ := ⟨hιQ.isInducing, hdQ⟩
  have hcomm' : ∀ e, πQ (ιQ e) = πP (ιP e) := fun e => (hcomm e).symm
  have hφc := diP.continuous_extend
    (exists_tendsto_all hπP hπQ hιP hιQ hrP hdP hcomm hfQ hubP)
  have hψc := diQ.continuous_extend
    (exists_tendsto_all hπQ hπP hιQ hιP hrQ hdQ hcomm' hfP hubQ)
  have hφe : ∀ e, diP.extend ιQ (ιP e) = ιQ e := diP.extend_eq hιQ.continuous
  have hψe : ∀ e, diQ.extend ιP (ιQ e) = ιP e := diQ.extend_eq hιP.continuous
  have h1 : diP.extend ιQ ∘ diQ.extend ιP = id :=
    DenseRange.equalizer hdQ (hφc.comp hψc) continuous_id (funext fun e => by
      simp only [Function.comp_apply, hψe, hφe, id])
  have h2 : diQ.extend ιP ∘ diP.extend ιQ = id :=
    DenseRange.equalizer hdP (hψc.comp hφc) continuous_id (funext fun e => by
      simp only [Function.comp_apply, hψe, hφe, id])
  have h3 : πQ ∘ diP.extend ιQ = πP :=
    DenseRange.equalizer hdP (hπQ.continuous.comp hφc) hπP.continuous (funext fun e => by
      simp only [Function.comp_apply, hφe, hcomm])
  exact ⟨⟨⟨diP.extend ιQ, diQ.extend ιP, fun x => congrFun h2 x, fun y => congrFun h1 y⟩,
    hφc, hψc⟩, hφe, fun x => congrFun h3 x⟩

end fill

end Artin

end StableAdams.EtaleHomotopyType

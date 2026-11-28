module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Branch germs of the reference fibre from a unibranch total space

The singular dévissage: with `unibranch_of_branch_germs` this makes the reference fibre of an elementary
fibration of a normal surface unibranch over the branch points.

Let `Pr : X → N × ℂ` be a closed map with finite fibres from a Hausdorff space, trivialized over an open part
`O ⊆ X` by `Ψ : N × F₀ ≃ₜ O` with `Pr (Ψ (v, f)) = (v, κ₀ f)`, let `v₀` have arbitrarily small path-connected
neighbourhoods, and let `X` be unibranch off `O`.

* **`branch_germs_of_unibranch`**: every point `e ∉ O` over `v₀` has, inside every neighbourhood, a preconnected set
  `Q ⊆ O ∩ Pr⁻¹({v₀} × ℂ)` containing all points of `O ∩ Pr⁻¹({v₀} × ℂ)` near `e`. `Q` is the transport to `v₀`
  of a unibranch germ `V ∩ O`; paths in the base keep it inside the local piece of `e`.
-/

noncomputable section

open Set Topology Metric

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {X N F₀ : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace N] [TopologicalSpace F₀]

set_option maxHeartbeats 1600000 in
/-- **Branch germs of the reference fibre.** -/
theorem branch_germs_of_unibranch {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr)
    (hfin : ∀ z, (Pr ⁻¹' {z}).Finite) {O : Set X} (Ψ : N × F₀ ≃ₜ O) {κ₀ : F₀ → ℂ}
    (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) {v₀ : N}
    (hlpc : ∀ S ∈ 𝓝 v₀, ∃ N' ∈ 𝓝 v₀, N' ⊆ S ∧ IsPathConnected N')
    (hub : ∀ x ∉ O, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O))
    {e : X} (he₀ : (Pr e).1 = v₀) (heO : e ∉ O) (Ũ : Set X) (hŨ : Ũ ∈ 𝓝 e) :
    ∃ V ∈ 𝓝 e, ∃ Q ⊆ O ∩ {x | (Pr x).1 = v₀}, IsPreconnected Q ∧
      V ∩ (O ∩ {x | (Pr x).1 = v₀}) ⊆ Q ∧ Q ⊆ Ũ := by
  classical
  set F := Pr ⁻¹' {Pr e}
  have heF : e ∈ F := rfl
  obtain ⟨W, hW, hdisj⟩ := (hfin (Pr e)).t2_separation
  obtain ⟨Ũ₀, hŨ₀Ũ, hŨ₀o, heŨ₀⟩ := mem_nhds_iff.1 hŨ
  set G := Ũ₀ ∪ ⋃ a ∈ F \ {e}, W a
  have hGo : IsOpen G := hŨ₀o.union (isOpen_biUnion fun a _ => (hW a).2)
  set G' := ⋃ a ∈ F, W a
  have hG'o : IsOpen G' := isOpen_biUnion fun a _ => (hW a).2
  have hK : IsOpen (Pr '' Gᶜ)ᶜ := (hcl _ hGo.isClosed_compl).isOpen_compl
  have hK' : IsOpen (Pr '' G'ᶜ)ᶜ := (hcl _ hG'o.isClosed_compl).isOpen_compl
  have heK : Pr e ∈ (Pr '' Gᶜ)ᶜ := by
    rintro ⟨x, hx, hxe⟩
    apply hx
    by_cases hxe' : x = e
    · exact Or.inl (hxe' ▸ heŨ₀)
    · exact Or.inr (mem_biUnion ⟨hxe, hxe'⟩ (hW x).1)
  have heK' : Pr e ∈ (Pr '' G'ᶜ)ᶜ := by
    rintro ⟨x, hx, hxe⟩
    exact hx (mem_biUnion hxe (hW x).1)
  have hnhds : (Pr '' Gᶜ)ᶜ ∩ (Pr '' G'ᶜ)ᶜ ∈ 𝓝 (Pr e) := Filter.inter_mem (hK.mem_nhds heK) (hK'.mem_nhds heK')
  rw [← Prod.mk.eta (p := Pr e), he₀, nhds_prod_eq] at hnhds
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.1 hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨N', hN', hN'S, hN'pc⟩ := hlpc S hS
  set Box : Set (N × ℂ) := N' ×ˢ ball (Pr e).2 ε
  have hBox : ∀ x, Pr x ∈ Box → x ∈ G ∧ x ∈ G' := fun x hx => by
    have := hST ⟨hN'S hx.1, hball hx.2⟩
    exact ⟨by_contra fun h => this.1 ⟨x, h, rfl⟩, by_contra fun h => this.2 ⟨x, h, rfl⟩⟩
  have hBoxn : Box ∈ 𝓝 (Pr e) := by
    rw [← Prod.mk.eta (p := Pr e), he₀, nhds_prod_eq]
    exact Filter.prod_mem_prod hN' (ball_mem_nhds _ hε)
  -- a unibranch germ inside the local piece
  obtain ⟨V, hV, hVsub, hVc⟩ := hub e heO (W e ∩ Pr ⁻¹' Box)
    (Filter.inter_mem ((hW e).2.mem_nhds (hW e).1) (hPr.continuousAt.preimage_mem_nhds hBoxn))
  set S₀ : Set (N × F₀) := {y | (Ψ y : X) ∈ V}
  have hS₀ : IsPreconnected S₀ := by
    have h1 : IsPreconnected ((Subtype.val : O → X) ⁻¹' V) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
      exact hVc
    have h2 : S₀ = Ψ.symm '' ((Subtype.val : O → X) ⁻¹' V) := by
      ext y
      constructor
      · intro hy; exact ⟨Ψ y, hy, Ψ.symm_apply_apply y⟩
      · rintro ⟨x, hx, rfl⟩; show ((Ψ (Ψ.symm x)) : X) ∈ V; rw [Ψ.apply_symm_apply]; exact hx
    rw [h2]; exact h1.image _ Ψ.symm.continuous.continuousOn
  set Q := (fun y : N × F₀ => (Ψ (v₀, y.2) : X)) '' S₀
  refine ⟨V, hV, Q, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨(Ψ (v₀, y.2)).2, by show (Pr (Ψ (v₀, y.2))).1 = v₀; rw [hΨ]⟩
  · exact hS₀.image _ (continuous_subtype_val.comp (Ψ.continuous.comp
      (continuous_const.prodMk continuous_snd))).continuousOn
  · rintro x ⟨hxV, hxO, hx₀⟩
    refine ⟨Ψ.symm ⟨x, hxO⟩, by show ((Ψ (Ψ.symm ⟨x, hxO⟩)) : X) ∈ V; rw [Ψ.apply_symm_apply]; exact hxV, ?_⟩
    have h1 : (Ψ.symm ⟨x, hxO⟩).1 = v₀ := by
      have := hΨ (Ψ.symm ⟨x, hxO⟩)
      rw [Ψ.apply_symm_apply] at this
      rw [← hx₀, this]
    show (Ψ (v₀, (Ψ.symm ⟨x, hxO⟩).2) : X) = x
    rw [← h1, Prod.mk.eta, Ψ.apply_symm_apply]
  · rintro _ ⟨y, hy, rfl⟩
    have hyV : (Ψ y : X) ∈ W e ∩ Pr ⁻¹' Box := hVsub hy
    have hyBox : Pr (Ψ y) ∈ Box := hyV.2
    rw [hΨ] at hyBox
    obtain ⟨γ, hγ⟩ := hN'pc.joinedIn _ hyBox.1 _ (mem_of_mem_nhds hN')
    set path : unitInterval → X := fun t => (Ψ (γ t, y.2) : X)
    have hpc : Continuous path := continuous_subtype_val.comp
      (Ψ.continuous.comp ((γ.continuous).prodMk continuous_const))
    have hpBox : ∀ t, Pr (path t) ∈ Box := fun t => by
      show Pr (Ψ (γ t, y.2)) ∈ Box
      rw [hΨ]; exact ⟨hγ t, hyBox.2⟩
    have hrange : range path ⊆ W e := by
      refine (isPreconnected_range hpc).subset_left_of_subset_union (hW e).2
        (isOpen_biUnion fun a _ => (hW a).2 : IsOpen (⋃ a ∈ F \ {e}, W a)) ?_ ?_ ⟨path 0, ⟨0, rfl⟩, ?_⟩
      · rw [Set.disjoint_iUnion₂_right]
        intro a ha
        exact hdisj heF ha.1 (Ne.symm ha.2)
      · rintro _ ⟨t, rfl⟩
        obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 (hBox _ (hpBox t)).2
        by_cases hae : a = e
        · exact Or.inl (hae ▸ hta)
        · exact Or.inr (mem_biUnion ⟨ha, hae⟩ hta)
      · show (Ψ (γ 0, y.2) : X) ∈ W e
        rw [γ.source]; exact hyV.1
    have h1 : path 1 ∈ W e := hrange ⟨1, rfl⟩
    have h2 := (hBox _ (hpBox 1)).1
    have h3 : path 1 = (Ψ (v₀, y.2) : X) := by show (Ψ (γ 1, y.2) : X) = _; rw [γ.target]
    show (Ψ (v₀, y.2) : X) ∈ Ũ
    rw [← h3]
    rcases h2 with h | h
    · exact hŨ₀Ũ h
    · obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 h
      exact absurd (Set.disjoint_left.1 (hdisj heF ha.1 (Ne.symm ha.2)) h1 hta) not_false

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberTrivialization
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Density of the covering part of the reference fibre


In the setting of `branch_germs_of_unibranch` and `full_fibre_triv` (a closed finite map `Pr : X → N × ℂ`, trivialized over `O` by `Ψ`, `X` unibranch off
`O`, small path-connected neighbourhoods in the base):

* **`exists_fibre_point_near`**: if `O` is dense, every neighbourhood of a point `e ∉ O` over `v₀` contains a point of
  `O` over `v₀` (transport of a point of `V ∩ O` to `v₀` along a base path stays in the local piece of `e`);
* **`dense_fibreCoord_compl`**: hence the covering part `κ⁻¹(Bsᶜ)` of the fibre over `v₀` is dense;
* **`full_fibre_triv'`**: `full_fibre_triv` without the fibre-density hypothesis.
-/

noncomputable section

open Set Topology Filter Metric

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {X N F₀ : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace N] [TopologicalSpace F₀]

set_option maxHeartbeats 1600000 in
/-- **Fibre points near points off the trivialized part.** -/
theorem exists_fibre_point_near {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr)
    (hfin : ∀ z, (Pr ⁻¹' {z}).Finite) {O : Set X} (Ψ : N × F₀ ≃ₜ O) {κ₀ : F₀ → ℂ}
    (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) (hOd : Dense O) {v₀ : N}
    (hlpc : ∀ S ∈ 𝓝 v₀, ∃ N' ∈ 𝓝 v₀, N' ⊆ S ∧ IsPathConnected N')
    {e : X} (he₀ : (Pr e).1 = v₀) (Ũ : Set X) (hŨ : Ũ ∈ 𝓝 e) :
    ∃ x ∈ Ũ, x ∈ O ∧ (Pr x).1 = v₀ := by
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
  -- a point of `O` in the local piece
  obtain ⟨x, hxP, hxO⟩ : ((W e ∩ Pr ⁻¹' Box) ∩ O).Nonempty :=
    mem_closure_iff_nhds.1 (hOd.closure_eq ▸ mem_univ e) _
      (Filter.inter_mem ((hW e).2.mem_nhds (hW e).1) (hPr.continuousAt.preimage_mem_nhds hBoxn))
  set y := Ψ.symm ⟨x, hxO⟩
  have hyx : (Ψ y : X) = x := by rw [Ψ.apply_symm_apply]
  have hyBox : Pr (Ψ y) ∈ Box := by rw [hyx]; exact hxP.2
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
      have : (γ 0, y.2) = y := by rw [γ.source]
      rw [this, hyx]; exact hxP.1
  have h1 : path 1 ∈ W e := hrange ⟨1, rfl⟩
  have h2 := (hBox _ (hpBox 1)).1
  have h3 : path 1 = (Ψ (v₀, y.2) : X) := by show (Ψ (γ 1, y.2) : X) = _; rw [γ.target]
  refine ⟨Ψ (v₀, y.2), ?_, (Ψ _).2, by rw [hΨ]⟩
  rw [← h3]
  rcases h2 with h | h
  · exact hŨ₀Ũ h
  · obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 h
    exact absurd (Set.disjoint_left.1 (hdisj heF ha.1 (Ne.symm ha.2)) h1 hta) not_false

/-- **The covering part of the reference fibre is dense.** -/
theorem dense_fibreCoord_compl {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr)
    (hfin : ∀ z, (Pr ⁻¹' {z}).Finite) {Bs : Set ℂ} (Ψ : N × F₀ ≃ₜ (Pr ⁻¹' {p | p.2 ∉ Bs})) {κ₀ : F₀ → ℂ}
    (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) (hOd : Dense (Pr ⁻¹' {p | p.2 ∉ Bs})) (v₀ : N)
    (hlpc : ∀ S ∈ 𝓝 v₀, ∃ N' ∈ 𝓝 v₀, N' ⊆ S ∧ IsPathConnected N') :
    Dense (fibreCoord Pr v₀ ⁻¹' Bsᶜ) := by
  intro e
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨t, ht, htU⟩ := (mem_nhds_induced Subtype.val e U).1 hU
  obtain ⟨x, hxt, hxO, hx₀⟩ := exists_fibre_point_near hPr hcl hfin Ψ hΨ hOd hlpc e.2 t ht
  exact ⟨⟨x, hx₀⟩, htU hxt, hxO⟩

/-- **The full-fibre trivialization, fibre density derived.** -/
theorem full_fibre_triv' [RegularSpace X] [T2Space N] [RegularSpace N] [Nonempty F₀] {Pr : X → N × ℂ}
    (hPr : Continuous Pr) (hcl : IsClosedMap Pr) (hfin : ∀ z, (Pr ⁻¹' {z}).Finite) {Bs : Set ℂ}
    (hBs : Bs.Finite) (Ψ : N × F₀ ≃ₜ (Pr ⁻¹' {p | p.2 ∉ Bs})) {κ₀ : F₀ → ℂ}
    (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) (hOd : Dense (Pr ⁻¹' {p | p.2 ∉ Bs}))
    (hub : ∀ x ∉ Pr ⁻¹' {p | p.2 ∉ Bs}, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Pr ⁻¹' {p | p.2 ∉ Bs}))
    (hlpc : ∀ v : N, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N') (v₀ : N)
    (hcovY : IsCoveringMapOn (fibreCoord Pr v₀) Bsᶜ) :
    ∃ e : X ≃ₜ N × fibreAt Pr v₀, ∀ x, ((e x).1, fibreCoord Pr v₀ (e x).2) = Pr x :=
  full_fibre_triv hPr hcl hfin hBs Ψ hΨ hOd hub hlpc v₀ hcovY
    (dense_fibreCoord_compl hPr hcl hfin Ψ hΨ hOd v₀ (hlpc v₀))

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.BranchGerms
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.UnibranchFiber
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.UnibranchExtension
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full-fibre trivializations of unibranch spaces over a strip

The singular dévissage: for a normal surface, the elementary-fibration trivialization of the covering part extends to the whole space over the base, with the full (singular, possibly branched) fibre.

Let `Pr : X → N × ℂ` be a continuous closed map with finite fibres from a regular Hausdorff space, `Bs ⊆ ℂ` finite,
`O = Pr⁻¹(N × Bsᶜ)` dense, trivialized by `Ψ : N × F₀ ≃ₜ O` with `Pr (Ψ (v, f)) = (v, κ₀ f)`, and `X` unibranch off
`O`. Let `Y` be the fibre over `v₀`, `κ : Y → ℂ` the fibre coordinate, a covering off `Bs` with `κ⁻¹(Bsᶜ)` dense.
Suppose every point of the regular Hausdorff base has arbitrarily small path-connected neighbourhoods.

* `κ_isProperMap`, `isClosedMap_fibreProd`: the fibre coordinate and `id × κ` are proper;
* **`full_fibre_triv`**: `X ≃ₜ N × Y` over `N × ℂ` (`Pr = id × κ` through the homeomorphism), extending
  `Ψ`. The fibre is unibranch by `unibranch_of_branch_germs` and `branch_germs_of_unibranch`, and `exists_homeomorph_extension` extends the homeomorphism of the dense parts.
-/

noncomputable section

open Set Topology Filter

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {X N F₀ : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X] [TopologicalSpace N] [T2Space N]
  [RegularSpace N] [TopologicalSpace F₀]

/-- The fibre over `v₀`. -/
abbrev fibreAt (Pr : X → N × ℂ) (v₀ : N) := {x : X // (Pr x).1 = v₀}

/-- The fibre coordinate. -/
def fibreCoord (Pr : X → N × ℂ) (v₀ : N) (y : fibreAt Pr v₀) : ℂ := (Pr y.1).2

omit [T2Space X] [RegularSpace X] [RegularSpace N] in
lemma κ_isProperMap {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr) (hfin : ∀ z, (Pr ⁻¹' {z}).Finite)
    (v₀ : N) : IsProperMap (fibreCoord Pr v₀) := by
  have hYc : IsClosed {x : X | (Pr x).1 = v₀} := isClosed_eq (continuous_fst.comp hPr) continuous_const
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_snd.comp (hPr.comp continuous_subtype_val),
    fun C hC => ?_, fun w => ?_⟩
  · have h1 : IsClosed (Pr '' (Subtype.val '' C)) := hcl _ (hYc.isClosedEmbedding_subtypeVal.isClosedMap _ hC)
    have h2 : fibreCoord Pr v₀ '' C = (fun w : ℂ => (v₀, w)) ⁻¹' (Pr '' (Subtype.val '' C)) := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, ⟨y, hy, rfl⟩, Prod.ext y.2 rfl⟩
      · rintro ⟨x, ⟨y, hy, rfl⟩, hxw⟩
        exact ⟨y, hy, congrArg Prod.snd hxw⟩
    rw [h2]; exact h1.preimage (continuous_const.prodMk continuous_id)
  · refine (((hfin (v₀, w)).preimage Subtype.val_injective.injOn).subset fun y hy => ?_).isCompact
    exact Prod.ext y.2 hy

omit [T2Space X] [RegularSpace X] [RegularSpace N] in
lemma isClosedMap_fibreProd {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr)
    (hfin : ∀ z, (Pr ⁻¹' {z}).Finite) (v₀ : N) :
    IsClosedMap (fun z : N × fibreAt Pr v₀ => (z.1, fibreCoord Pr v₀ z.2)) :=
  (isProperMap_id.prodMap (κ_isProperMap hPr hcl hfin v₀)).isClosedMap

set_option maxHeartbeats 3200000 in
/-- **The full-fibre trivialization.** -/
theorem full_fibre_triv [Nonempty F₀] {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr)
    (hfin : ∀ z, (Pr ⁻¹' {z}).Finite) {Bs : Set ℂ} (hBs : Bs.Finite)
    (Ψ : N × F₀ ≃ₜ (Pr ⁻¹' {p | p.2 ∉ Bs})) {κ₀ : F₀ → ℂ} (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2))
    (hOd : Dense (Pr ⁻¹' {p | p.2 ∉ Bs}))
    (hub : ∀ x ∉ Pr ⁻¹' {p | p.2 ∉ Bs}, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Pr ⁻¹' {p | p.2 ∉ Bs}))
    (hlpc : ∀ v : N, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N') (v₀ : N)
    (hcovY : IsCoveringMapOn (fibreCoord Pr v₀) Bsᶜ) (hYd : Dense (fibreCoord Pr v₀ ⁻¹' Bsᶜ)) :
    ∃ e : X ≃ₜ N × fibreAt Pr v₀, ∀ x, ((e x).1, fibreCoord Pr v₀ (e x).2) = Pr x := by
  classical
  let O : Set X := Pr ⁻¹' {p | p.2 ∉ Bs}
  let Y := fibreAt Pr v₀
  let κ := fibreCoord Pr v₀
  have hκc : Continuous κ := continuous_snd.comp (hPr.comp continuous_subtype_val)
  have hκcl : IsClosedMap κ := (κ_isProperMap hPr hcl hfin v₀).isClosedMap
  have hκfin : ∀ w, (κ ⁻¹' {w}).Finite := fun w =>
    ((hfin (v₀, w)).preimage Subtype.val_injective.injOn).subset fun y hy => Prod.ext y.2 hy
  -- the transported fibre point
  have hmemY : ∀ f : F₀, (Pr (Ψ (v₀, f) : X)).1 = v₀ := fun f => by rw [hΨ]
  let ι : F₀ → Y := fun f => ⟨Ψ (v₀, f), hmemY f⟩
  have hικ : ∀ f, κ (ι f) = κ₀ f := fun f => by show (Pr (Ψ (v₀, f) : X)).2 = _; rw [hΨ]
  have hι : Continuous ι := (continuous_subtype_val.comp (Ψ.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _
  have hκ₀ : ∀ y, (Ψ.symm y).2 = (Ψ.symm y).2 := fun _ => rfl
  obtain ⟨f₀⟩ := ‹Nonempty F₀›
  -- the two partial maps
  let ψ₀ : X → N × Y := fun x => if hx : x ∈ O then ((Ψ.symm ⟨x, hx⟩).1, ι (Ψ.symm ⟨x, hx⟩).2) else ((Pr x).1, ι f₀)
  let φ₀ : N × Y → X := fun z => if hz : z.2.1 ∈ O then (Ψ (z.1, (Ψ.symm ⟨z.2.1, hz⟩).2) : X) else z.2.1
  have hψ₀ : ∀ x (hx : x ∈ O), ψ₀ x = ((Ψ.symm ⟨x, hx⟩).1, ι (Ψ.symm ⟨x, hx⟩).2) := fun x hx => by
    simp only [ψ₀, hx, ↓reduceDIte]
  have hφ₀ : ∀ z (hz : z.2.1 ∈ O), φ₀ z = (Ψ (z.1, (Ψ.symm ⟨z.2.1, hz⟩).2) : X) := fun z hz => by
    simp only [φ₀, hz, ↓reduceDIte]
  have hsymm1 : ∀ x (hx : x ∈ O), Pr x = ((Ψ.symm ⟨x, hx⟩).1, κ₀ (Ψ.symm ⟨x, hx⟩).2) := fun x hx => by
    rw [← hΨ, Ψ.apply_symm_apply]
  have hYO : ∀ y : Y, y.1 ∈ O ↔ y ∈ κ ⁻¹' Bsᶜ := fun y => Iff.rfl
  have hsymm2 : ∀ (y : Y) (hy : y.1 ∈ O), (Ψ.symm ⟨y.1, hy⟩).1 = v₀ := fun y hy => by
    have := congrArg Prod.fst (hsymm1 y.1 hy)
    exact this.symm.trans y.2
  -- ψ₀ is continuous on `O`
  have hψc : ContinuousOn ψ₀ O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : O.domRestrict ψ₀ = fun x : O => ((Ψ.symm x).1, ι (Ψ.symm x).2) := funext fun x => hψ₀ x.1 x.2
    rw [this]
    exact (continuous_fst.comp Ψ.symm.continuous).prodMk (hι.comp (continuous_snd.comp Ψ.symm.continuous))
  set O' : Set (N × Y) := {z | z.2.1 ∈ O}
  have hφc : ContinuousOn φ₀ O' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : O'.domRestrict φ₀ = fun z : O' => (Ψ (z.1.1, (Ψ.symm ⟨z.1.2.1, z.2⟩).2) : X) :=
      funext fun z => hφ₀ z.1 z.2
    rw [this]
    refine continuous_subtype_val.comp (Ψ.continuous.comp ?_)
    refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp (Ψ.symm.continuous.comp ?_))
    exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have hO'd : Dense O' := by
    have : O' = univ ×ˢ (κ ⁻¹' Bsᶜ) := by ext z; simp [O', hYO]
    rw [this]; exact dense_univ.prod hYd
  -- unibranch fibre
  have hgerm : ∀ e : Y, κ e ∈ Bs → ∀ U ∈ 𝓝 e, ∃ U' ∈ 𝓝 e, ∃ Q ⊆ κ ⁻¹' Bsᶜ, IsPreconnected Q ∧
      U' ∩ κ ⁻¹' Bsᶜ ⊆ Q ∧ Q ⊆ U := by
    intro e he U hU
    obtain ⟨t, ht, htU⟩ := (mem_nhds_induced Subtype.val e U).1 hU
    obtain ⟨V, hV, Q, hQO, hQc, hVQ, hQt⟩ := branch_germs_of_unibranch hPr hcl hfin Ψ hΨ (hlpc v₀) hub e.2
      (fun h => h he) t ht
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
      Subtype.val ⁻¹' Q, fun y hy => (hQO hy).1, ?_, ?_, fun y hy => htU (hQt hy)⟩
    · have himg : (Subtype.val : Y → X) '' (Subtype.val ⁻¹' Q) = Q :=
        image_preimage_eq_of_subset fun x hx => ⟨⟨x, (hQO hx).2⟩, rfl⟩
      exact ((Topology.IsInducing.subtypeVal (t := {x : X | (Pr x).1 = v₀})).isPreconnected_image
        (s := Subtype.val ⁻¹' Q)).1 (by convert hQc using 1)
    · rintro y ⟨hyV, hyB⟩
      exact hVQ ⟨hyV, hyB, y.2⟩
  have hubY : ∀ z ∉ O', ∀ U ∈ 𝓝 z, ∃ V ∈ 𝓝 z, V ⊆ U ∧ IsPreconnected (V ∩ O') := by
    intro z hz U hU
    rw [nhds_prod_eq] at hU
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 hU
    obtain ⟨N', hN', hN'S, hN'pc⟩ := hlpc z.1 S hS
    have hzB : κ z.2 ∈ Bs := by by_contra h; exact hz h
    obtain ⟨Vy, hVy, hVyT, hVyc⟩ := unibranch_of_branch_germs hκc hκcl hκfin hBs hcovY hgerm z.2 hzB T hT
    refine ⟨N' ×ˢ Vy, by rw [nhds_prod_eq]; exact prod_mem_prod hN' hVy,
      fun p hp => hST ⟨hN'S hp.1, hVyT hp.2⟩, ?_⟩
    have : N' ×ˢ Vy ∩ O' = N' ×ˢ (Vy ∩ κ ⁻¹' Bsᶜ) := by
      ext p; simp only [mem_inter_iff, mem_prod, O', mem_preimage, mem_compl_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [this]; exact hN'pc.isConnected.isPreconnected.prod hVyc
  -- the extension
  have hfinp' : ∀ w, ((fun z : N × Y => (z.1, κ z.2)) ⁻¹' {w}).Finite := fun w => by
    refine ((Set.finite_singleton w.1).prod (hκfin w.2)).subset fun z hz => ?_
    have hz' : (z.1, κ z.2) = w := hz
    exact ⟨congrArg Prod.fst hz', by have := congrArg Prod.snd hz'; exact this⟩
  have c1 : ∀ x ∈ O, (fun z : N × Y => (z.1, κ z.2)) (ψ₀ x) = Pr x := fun x hx => by
    show ((ψ₀ x).1, κ (ψ₀ x).2) = Pr x
    rw [hψ₀ x hx, hsymm1 x hx, hικ]
  have c2 : ∀ z ∈ O', Pr (φ₀ z) = (fun z : N × Y => (z.1, κ z.2)) z := fun z hz => by
    rw [hφ₀ z hz, hΨ]
    refine Prod.ext rfl ?_
    show κ₀ (Ψ.symm ⟨z.2.1, hz⟩).2 = (Pr z.2.1).2
    rw [hsymm1 z.2.1 hz]
  have c3 : ∀ x ∈ O, ψ₀ x ∈ O' := fun x hx => by
    rw [hψ₀ x hx]
    show (Ψ (v₀, (Ψ.symm ⟨x, hx⟩).2) : X) ∈ O
    exact (Ψ _).2
  have c4 : ∀ z ∈ O', φ₀ z ∈ O := fun z hz => by rw [hφ₀ z hz]; exact (Ψ _).2
  have c5 : ∀ x ∈ O, φ₀ (ψ₀ x) = x := fun x hx => by
    rw [hψ₀ x hx, hφ₀ _ (Ψ _).2]
    show (Ψ ((Ψ.symm ⟨x, hx⟩).1, (Ψ.symm ⟨(Ψ (v₀, (Ψ.symm ⟨x, hx⟩).2) : X), (Ψ _).2⟩).2) : X) = x
    rw [Subtype.coe_eta, Ψ.symm_apply_apply, Prod.mk.eta, Ψ.apply_symm_apply]
  have c6 : ∀ z ∈ O', ψ₀ (φ₀ z) = z := fun z hz => by
    rw [hφ₀ z hz, hψ₀ _ (Ψ _).2]
    have h1 := hsymm2 z.2 hz
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (Ψ.symm ⟨(Ψ (z.1, (Ψ.symm ⟨z.2.1, hz⟩).2) : X), (Ψ _).2⟩).1 = z.1
      rw [Subtype.coe_eta, Ψ.symm_apply_apply]
    · show (Ψ (v₀, (Ψ.symm ⟨(Ψ (z.1, (Ψ.symm ⟨z.2.1, hz⟩).2) : X), (Ψ _).2⟩).2) : X) = z.2.1
      rw [Subtype.coe_eta, Ψ.symm_apply_apply]
      have h2 : ((v₀, (Ψ.symm ⟨z.2.1, hz⟩).2) : N × F₀) = Ψ.symm ⟨z.2.1, hz⟩ := Prod.ext h1.symm rfl
      rw [h2, Ψ.apply_symm_apply]
  obtain ⟨e, -, he1, -⟩ := exists_homeomorph_extension hcl hfin (isClosedMap_fibreProd hPr hcl hfin v₀) hfinp'
    hPr (continuous_fst.prodMk (hκc.comp continuous_snd)) hOd hO'd hψc hφc c1 c2 c3 c4 c5 c6 hub hubY
  exact ⟨e, he1⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling

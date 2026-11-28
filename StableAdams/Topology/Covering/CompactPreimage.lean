module

public import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite coverings are proper

`isCompact_preimage_of_finite_covering`: for a covering map `f : E → B` with finite fibres onto a
Hausdorff locally compact space, preimages of compact sets are compact.
-/

open Set Filter Topology

namespace StableAdams.EtaleHomotopyType

namespace RDom

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

lemma isCompact_preimage_of_isEvenlyCovered {f : E → B} {I : Type*} [TopologicalSpace I]
    [CompactSpace I] {U : Set B} (H : f ⁻¹' U ≃ₜ U × I) (hH : ∀ x, (H x).1.1 = f x)
    {L : Set B} (hL : IsCompact L) (hLU : L ⊆ U) : IsCompact (f ⁻¹' L) := by
  have e : f ⁻¹' L = Subtype.val '' (H.symm '' ((Subtype.val ⁻¹' L) ×ˢ univ)) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x, hLU hx⟩, ⟨H ⟨x, hLU hx⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      change ((H ⟨x, hLU hx⟩).1 : B) ∈ L
      rw [hH]; exact hx
    · rintro ⟨x', ⟨p, ⟨hp, -⟩, rfl⟩, rfl⟩
      change f (H.symm p : E) ∈ L
      rw [← hH, H.apply_symm_apply]; exact hp
  have hL' : IsCompact (Subtype.val ⁻¹' L : Set U) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 hLU]
    exact hL
  rw [e]
  exact ((hL'.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val

/-- **Finite coverings are proper.** -/
theorem isCompact_preimage_of_finite_covering [T2Space B] [LocallyCompactSpace B]
    {f : E → B} (hf : IsCoveringMap f) (hfin : ∀ b, (f ⁻¹' {b}).Finite) {K : Set B}
    (hK : IsCompact K) : IsCompact (f ⁻¹' K) := by
  classical
  have hloc : ∀ b, ∃ C ∈ 𝓝 b, IsCompact (f ⁻¹' (K ∩ C)) := by
    intro b
    haveI : Finite (f ⁻¹' {b}) := (hfin b).to_subtype
    obtain ⟨_, U, hbU, hU, -, H, hH⟩ := hf b
    obtain ⟨C, hCb, hCU, hC⟩ := local_compact_nhds (hU.mem_nhds hbU)
    exact ⟨C, hCb, isCompact_preimage_of_isEvenlyCovered H hH (hK.inter_right hC.isClosed)
      (inter_subset_right.trans hCU)⟩
  choose C hC hCc using hloc
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover C fun b _ => hC b
  have e : f ⁻¹' K = ⋃ b ∈ t, f ⁻¹' (K ∩ C b) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (htK hx)
      exact ⟨b, hb, hx, hxb⟩
    · rintro ⟨b, -, hx, -⟩; exact hx
  rw [e]
  exact t.isCompact_biUnion fun b _ => hCc b

end RDom

end StableAdams.EtaleHomotopyType

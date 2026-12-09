module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Strong local contractibility: normed spaces, locality, local homeomorphisms

* `stronglyLocallyContractibleSpace_normed`: real normed spaces are strongly locally contractible
  (balls are convex);
* `slc_of_local`: strong local contractibility is local (open
  neighbourhoods);
* `IsLocalHomeomorph.stronglyLocallyContractibleSpace`: it pulls back along local homeomorphisms;
* `Homeomorph.stronglyLocallyContractibleSpace`: transfer along homeomorphisms.
-/

open Topology Filter Set

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Real normed spaces are strongly locally contractible.** -/
instance stronglyLocallyContractibleSpace_normed (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : StronglyLocallyContractibleSpace E :=
  .of_bases (fun x => Metric.nhds_basis_ball (x := x)) fun x _ hr =>
    (convex_ball x _).contractibleSpace ⟨x, Metric.mem_ball_self hr⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Strong local contractibility is local.** -/
theorem slc_of_local
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ StronglyLocallyContractibleSpace U) :
    StronglyLocallyContractibleSpace X where
  contractible_basis x := by
    rw [hasBasis_self]
    intro t ht
    obtain ⟨U, hU, hxU, hslc⟩ := h x
    have hpre : (Subtype.val ⁻¹' t : Set U) ∈ 𝓝 (⟨x, hxU⟩ : U) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds ht
    obtain ⟨s, ⟨hs, hsc⟩, hst⟩ := (contractible_basis (⟨x, hxU⟩ : U)).mem_iff.1 hpre
    have he : IsOpenEmbedding (Subtype.val : U → X) := hU.isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' s, ?_, ?_, ?_⟩
    · exact he.image_mem_nhds.2 hs
    · exact (he.isEmbedding.homeomorphImage s).symm.contractibleSpace
    · rintro _ ⟨y, hy, rfl⟩
      exact hst hy

/-- **Transfer along homeomorphisms.** -/
theorem Homeomorph.stronglyLocallyContractibleSpace' [StronglyLocallyContractibleSpace Y]
    (e : X ≃ₜ Y) : StronglyLocallyContractibleSpace X :=
  e.isOpenEmbedding.stronglyLocallyContractibleSpace

/-- **Strong local contractibility pulls back along local homeomorphisms.** -/
theorem IsLocalHomeomorph.stronglyLocallyContractibleSpace [StronglyLocallyContractibleSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) : StronglyLocallyContractibleSpace X := by
  refine slc_of_local fun x => ?_
  obtain ⟨e, hxe, rfl⟩ := hf x
  exact ⟨e.source, e.open_source, hxe, e.isOpenEmbedding_restrict.stronglyLocallyContractibleSpace⟩

end Artin

end StableAdams.EtaleHomotopyType

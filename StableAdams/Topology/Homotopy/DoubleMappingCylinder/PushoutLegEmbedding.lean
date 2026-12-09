module

public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
import Mathlib.Tactic.TypeStar
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Embeddings of the second leg of an ordinary pushout

For `A ⊂ B` and `f : A → X`:

* `isClosedEmbedding_inB_on`: on a closed subset `S ⊂ B` disjoint from `A`, `inB` is a closed
  embedding;
* `isClosedEmbedding_inB`: if `A` is closed and `f` is a closed embedding, `inB` is a closed
  embedding.
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.NDR Topology

namespace StableAdams.SimplicialSpaceRealization

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {A : Set B} {f : C(A, X)}

theorem inB_injective_of (hf : Function.Injective f) : Function.Injective (Pushout.inB f) := by
  intro b b' h
  by_cases hb : b ∈ A
  · by_cases hb' : b' ∈ A
    · have e := congrArg Pushout.classify h
      rw [Pushout.classify_inB_of_mem hb, Pushout.classify_inB_of_mem hb', Sum.inl.injEq] at e
      exact congrArg Subtype.val (hf e)
    · have e := congrArg Pushout.classify h
      rw [Pushout.classify_inB_of_mem hb, Pushout.classify_inB_of_notMem hb'] at e
      exact absurd e Sum.inl_ne_inr
  · exact Pushout.eq_of_inB_eq hb h

/-- **`inB` is a closed embedding** when `A` is closed and `f` is a closed embedding. -/
theorem isClosedEmbedding_inB (hA : IsClosed A) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (Pushout.inB f) := by
  refine .of_continuous_injective_isClosedMap (Pushout.inB f).continuous
    (inB_injective_of hf.injective) fun C hC => ?_
  rw [← Pushout.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  refine ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' (Pushout.mk ⁻¹' (Pushout.inB f '' C)) = C := by
      ext b
      exact (inB_injective_of hf.injective).mem_set_image
    rw [this]; exact hC
  · have : Sum.inr ⁻¹' (Pushout.mk ⁻¹' (Pushout.inB f '' C)) = f '' (Subtype.val ⁻¹' C) := by
      ext x
      change Pushout.inX f x ∈ Pushout.inB f '' C ↔ _
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨c, hc, hcx⟩
        obtain ⟨hcA, rfl⟩ := Pushout.inB_eq_inX_iff.1 hcx
        exact ⟨⟨c, hcA⟩, hc, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.1, ha, Pushout.inB_eq_inX a⟩
    rw [this]
    exact hf.isClosedMap _ (hC.preimage continuous_subtype_val)

/-- **On a closed set disjoint from `A`, `inB` is a closed embedding.** -/
theorem isClosedEmbedding_inB_on {S : Set B} (hS : IsClosed S) (hSA : Disjoint S A) :
    IsClosedEmbedding (fun s : S => Pushout.inB f s.1) := by
  have hinj : Function.Injective (fun s : S => Pushout.inB f s.1) := fun s s' h =>
    Subtype.ext (Pushout.eq_of_inB_eq (Set.disjoint_left.1 hSA s.2) h)
  refine .of_continuous_injective_isClosedMap
    ((Pushout.inB f).continuous.comp continuous_subtype_val) hinj fun C hC => ?_
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  rw [← Pushout.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  refine ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' (Pushout.mk ⁻¹' ((fun s : S => Pushout.inB f s.1) '' (Subtype.val ⁻¹' C'))) =
        C' ∩ S := by
      ext b
      change Pushout.inB f b ∈ ((fun s : S => Pushout.inB f s.1) '' (Subtype.val ⁻¹' C')) ↔ _
      simp only [mem_image, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨s, hs, hsb⟩
        by_cases hbA : b ∈ A
        · exfalso
          have := congrArg Pushout.classify hsb
          rw [Pushout.classify_inB_of_notMem (Set.disjoint_left.1 hSA s.2),
            Pushout.classify_inB_of_mem hbA] at this
          exact Sum.inr_ne_inl this
        · have := Pushout.eq_of_inB_eq (Set.disjoint_left.1 hSA s.2) hsb
          exact ⟨this ▸ hs, this ▸ s.2⟩
      · rintro ⟨hb, hbS⟩
        exact ⟨⟨b, hbS⟩, hb, rfl⟩
    rw [this]; exact hC'.inter hS
  · have : Sum.inr ⁻¹' (Pushout.mk ⁻¹' ((fun s : S => Pushout.inB f s.1) '' (Subtype.val ⁻¹' C'))) =
        ∅ := by
      ext x
      change Pushout.inX f x ∈ ((fun s : S => Pushout.inB f s.1) '' (Subtype.val ⁻¹' C')) ↔ _
      simp only [mem_image, mem_preimage, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s _ hsx
      obtain ⟨hA', -⟩ := Pushout.inB_eq_inX_iff.1 hsx
      exact Set.disjoint_left.1 hSA s.2 hA'
    rw [this]; exact isClosed_empty

end StableAdams.SimplicialSpaceRealization

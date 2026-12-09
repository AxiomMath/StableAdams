module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.Category.TopCat.Limits.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.TypesPushoutMono

@[expose] public section

open CategoryTheory Limits Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient

structure Diagram where
  L : TopCat.{u}
  E : TopCat.{u}
  B : TopCat.{u}
  Q : TopCat.{u}
  i : L ⟶ E
  r : L ⟶ B
  q : E ⟶ Q
  s : B ⟶ Q
  pE : E ⟶ B
  pQ : Q ⟶ B
  pushout : IsPushout i r q s
  q_proj : q ≫ pQ = pE
  s_proj : s ≫ pQ = 𝟙 B

namespace Diagram

variable (D : Diagram.{u})

theorem pQ_q (x : D.E) : D.pQ (D.q x) = D.pE x :=
  ConcreteCategory.congr_hom D.q_proj x

theorem pQ_s (b : D.B) : D.pQ (D.s b) = b :=
  ConcreteCategory.congr_hom D.s_proj b

theorem r_apply (a : D.L) : D.r a = D.pE (D.i a) := by
  have h := ConcreteCategory.congr_hom D.pushout.w a
  have hp := congrArg D.pQ h
  simpa only [ConcreteCategory.comp_apply, pQ_q, pQ_s] using hp.symm

abbrev FE (b : D.B) := ↥(D.pE ⁻¹' {b})
abbrev FQ (b : D.B) := ↥(D.pQ ⁻¹' {b})

def fibreMap (b : D.B) : C(D.FE b ⊕ PUnit.{u + 1}, D.FQ b) where
  toFun := Sum.elim (fun x => ⟨D.q x.1, (D.pQ_q x.1).trans x.2⟩)
    (fun _ => ⟨D.s b, D.pQ_s b⟩)
  continuous_toFun := continuous_sum_dom.2
    ⟨(D.q.hom.continuous.comp continuous_subtype_val).subtype_mk _, continuous_const⟩

def InCollapse (b : D.B) : D.FE b ⊕ PUnit.{u + 1} → Prop :=
  Sum.elim (fun x => x.1 ∈ Set.range D.i) (fun _ => True)

theorem fibreMap_surjective (b : D.B) : Function.Surjective (D.fibreMap b) := by
  rintro ⟨z, hz⟩
  rcases Types.eq_or_eq_of_isPushout (D.pushout.map (forget TopCat)) z with ⟨x, rfl⟩ | ⟨b', rfl⟩
  · exact ⟨Sum.inl ⟨x, (D.pQ_q x).symm.trans hz⟩, rfl⟩
  · have : b' = b := (D.pQ_s b').symm.trans hz
    subst this
    exact ⟨Sum.inr PUnit.unit, rfl⟩

theorem isQuotientMap_fibreMap [T2Space D.B] (b : D.B) :
    IsQuotientMap (D.fibreMap b) := by
  have hFQ : IsClosed (D.pQ ⁻¹' {b}) :=
    isClosed_singleton.preimage D.pQ.hom.continuous
  have hFE : IsClosed (D.pE ⁻¹' {b}) :=
    isClosed_singleton.preimage D.pE.hom.continuous
  refine isQuotientMap_iff_isClosed.2 ⟨D.fibreMap_surjective b, fun C => ⟨fun h =>
    h.preimage (D.fibreMap b).continuous, fun h => ?_⟩⟩
  rw [hFQ.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
  set K := (Subtype.val '' C : Set D.Q)
  have hL : IsClosed (D.q ⁻¹' K) := by
    have he : D.q ⁻¹' K = Subtype.val '' (Sum.inl ⁻¹' (D.fibreMap b ⁻¹' C) : Set (D.FE b)) := by
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hx : x ∈ D.pE ⁻¹' {b} := (D.pQ_q x).symm.trans (hzx ▸ z.2)
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        change (⟨D.q x, _⟩ : D.FQ b) ∈ C
        convert hz using 1
        exact Subtype.ext hzx.symm
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩
    rw [he]
    exact hFE.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 (h.preimage continuous_inl)
  have hR : IsClosed (D.s ⁻¹' K) := by
    have hsub : D.s ⁻¹' K ⊆ {b} := fun b' hb' => by
      obtain ⟨z, -, hz⟩ := hb'
      exact (D.pQ_s b').symm.trans (hz ▸ z.2)
    exact (Set.subsingleton_singleton.anti hsub).isClosed
  refine (TopCat.isClosed_iff_of_isColimit _ D.pushout.isColimit K).2 ?_
  rintro (_ | _ | _)
  · change IsClosed ((D.i ≫ D.q) ⁻¹' K)
    change IsClosed (D.i ⁻¹' (D.q ⁻¹' K))
    exact hL.preimage D.i.hom.continuous
  · exact hL
  · exact hR

theorem fibreMap_eq_iff (hi : Function.Injective D.i) (b : D.B)
    (x y : D.FE b ⊕ PUnit.{u + 1}) :
    D.fibreMap b x = D.fibreMap b y ↔ x = y ∨ (D.InCollapse b x ∧ D.InCollapse b y) := by
  have : Mono ((forget TopCat).map D.i) := (mono_iff_injective _).2 hi
  have hp := D.pushout.map (forget TopCat)
  have hqq (x y : D.E) : D.q x = D.q y ↔
      x = y ∨ ∃ a a', D.r a = D.r a' ∧ x = D.i a ∧ y = D.i a' :=
    StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient.types_inl_eq_inl_iff hp.isColimit x y
  have hqs (x : D.E) (b' : D.B) : D.q x = D.s b' ↔
      ∃ a, D.i a = x ∧ D.r a = b' :=
    Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hp.isColimit hi x b'
  have key : ∀ x : D.FE b, (∃ a, D.i a = x.1 ∧ D.r a = b) ↔ x.1 ∈ Set.range D.i := fun x =>
    ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha, (D.r_apply a).trans (ha ▸ x.2)⟩⟩
  rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
  · rw [Subtype.ext_iff]
    change D.q x.1 = D.q y.1 ↔ _
    rw [hqq, Sum.inl.injEq, Subtype.ext_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, a', -, ha, ha'⟩
      exact ⟨⟨a, ha.symm⟩, ⟨a', ha'.symm⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩
      refine ⟨a, a', ?_, ha.symm, ha'.symm⟩
      rw [D.r_apply, D.r_apply, ha, ha', x.2, y.2]
  · rw [Subtype.ext_iff]
    change D.q x.1 = D.s b ↔ _
    rw [hqs, key]
    simp [InCollapse]
  · rw [Subtype.ext_iff]
    change D.s b = D.q y.1 ↔ _
    rw [eq_comm, hqs, key]
    simp [InCollapse]
  · simp [fibreMap, InCollapse]

def fibreHomeo [T2Space D.B] (b : D.B) :
    Quotient (Setoid.ker (D.fibreMap b)) ≃ₜ D.FQ b :=
  (D.isQuotientMap_fibreMap b).homeomorph

theorem fibreHomeo_mk [T2Space D.B] (b : D.B) (x : D.FE b ⊕ PUnit.{u + 1}) :
    D.fibreHomeo b (Quotient.mk _ x) = D.fibreMap b x := rfl

theorem fibreHomeo_inl [T2Space D.B] (b : D.B) (x : D.FE b) :
    (D.fibreHomeo b (Quotient.mk _ (Sum.inl x))).1 = D.q x.1 := rfl

theorem fibreHomeo_point [T2Space D.B] (b : D.B) :
    (D.fibreHomeo b (Quotient.mk _ (Sum.inr PUnit.unit))).1 = D.s b := rfl

end Diagram

end StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient

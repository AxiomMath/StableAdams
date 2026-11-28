module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Algebra.Order.Module.Field
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Attaching compact Hausdorff spaces along closed subspaces

Let `B, C` be compact Hausdorff, `A` compact, `l : A → B` injective and `t : A → C`
continuous. The topological pushout `B ∪_A C` is compact Hausdorff.
-/

open CategoryTheory Limits Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Attach

section General

variable {S P : Type*} [TopologicalSpace S] [TopologicalSpace P]

/-- A quotient of a compact Hausdorff space by a closed relation is Hausdorff. -/
theorem t2Space_of_quotient [CompactSpace S] [T2Space S] {q : S → P} (hc : Continuous q)
    (hs : Function.Surjective q) (hcl : ∀ F : Set P, IsClosed (q ⁻¹' F) → IsClosed F)
    (hR : IsClosed {x : S × S | q x.1 = q x.2}) : T2Space P := by
  have sat : ∀ F : Set S, IsClosed F → IsClosed (q '' F) := by
    intro F hF
    apply hcl
    have : q ⁻¹' (q '' F) = Prod.snd '' ({x : S × S | q x.1 = q x.2} ∩ F ×ˢ Set.univ) := by
      ext s
      constructor
      · rintro ⟨s', hs', he⟩
        exact ⟨(s', s), ⟨he, hs', trivial⟩, rfl⟩
      · rintro ⟨⟨s', s''⟩, ⟨he, hs', -⟩, rfl⟩
        exact ⟨s', hs', he⟩
    rw [this]
    exact isClosedMap_snd_of_compactSpace _ (hR.inter (hF.prod isClosed_univ))
  have fib : ∀ p : P, IsClosed (q ⁻¹' {p}) := by
    intro p
    obtain ⟨s, rfl⟩ := hs p
    have := sat {s} isClosed_singleton
    rw [Set.image_singleton] at this
    exact this.preimage hc
  refine ⟨fun p p' hne => ?_⟩
  obtain ⟨U, V, hU, hV, hFU, hFV, hUV⟩ := normal_separation (fib p) (fib p')
    (Set.disjoint_left.2 fun s h1 h2 => hne ((Set.mem_singleton_iff.1 h1).symm.trans h2))
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (sat _ hU.isClosed_compl).isOpen_compl,
    (sat _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨s, hs', he⟩
    exact hs' (hFU (Set.mem_singleton_iff.2 he))
  · rintro ⟨s, hs', he⟩
    exact hs' (hFV (Set.mem_singleton_iff.2 he))
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨s, rfl⟩ := hs z
    by_cases hsU : s ∈ U
    · exact hz' ⟨s, fun hsV => Set.disjoint_left.1 hUV hsU hsV, rfl⟩
    · exact hz ⟨s, hsU, rfl⟩

end General

section Explicit

variable {A B C P : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace P]

/-- The attachment lemma for explicitly described pushouts. -/
theorem compact_t2_of_attach [CompactSpace A] [CompactSpace B] [T2Space B] [CompactSpace C]
    [T2Space C] {l : A → B} {t : A → C} {b : B → P} {r : C → P} (hl : Continuous l)
    (ht : Continuous t) (hb : Continuous b) (hr : Continuous r)
    (hcomm : ∀ a, b (l a) = r (t a))
    (hsurj : ∀ p, (∃ x, b x = p) ∨ ∃ c, r c = p)
    (hcl : ∀ F : Set P, IsClosed (b ⁻¹' F) → IsClosed (r ⁻¹' F) → IsClosed F)
    (hbb : ∀ x x', b x = b x' → x = x' ∨ ∃ a a', l a = x ∧ l a' = x' ∧ t a = t a')
    (hbr : ∀ x c, b x = r c → ∃ a, l a = x ∧ t a = c)
    (hrr : Function.Injective r) : CompactSpace P ∧ T2Space P := by
  let q : B ⊕ C → P := Sum.elim b r
  have hq : Continuous q := hb.sumElim hr
  have hs : Function.Surjective q := by
    intro p
    rcases hsurj p with ⟨x, hx⟩ | ⟨c, hc⟩
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr c, hc⟩
  refine ⟨⟨by simpa [hs.range_eq] using isCompact_univ.image hq⟩, ?_⟩
  refine t2Space_of_quotient hq hs (fun F hF => hcl F ?_ ?_) ?_
  · exact hF.preimage continuous_inl
  · exact hF.preimage continuous_inr
  -- the four compact graphs
  let D : Set ((B ⊕ C) × (B ⊕ C)) := Set.range fun s : B ⊕ C => (s, s)
  let K : Set (A × A) := {aa | t aa.1 = t aa.2}
  have hK : IsClosed K := isClosed_eq (ht.comp continuous_fst) (ht.comp continuous_snd)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  let G₁ : Set ((B ⊕ C) × (B ⊕ C)) :=
    Set.range fun aa : K => (Sum.inl (l aa.1.1), Sum.inl (l aa.1.2))
  let G₂ : Set ((B ⊕ C) × (B ⊕ C)) := Set.range fun a : A => (Sum.inl (l a), Sum.inr (t a))
  let G₃ : Set ((B ⊕ C) × (B ⊕ C)) := Set.range fun a : A => (Sum.inr (t a), Sum.inl (l a))
  have hD : IsClosed D := (isCompact_range (continuous_id.prodMk continuous_id)).isClosed
  have hG₁ : IsClosed G₁ := (isCompact_range ((continuous_inl.comp
    (hl.comp (continuous_fst.comp continuous_subtype_val))).prodMk
    (continuous_inl.comp (hl.comp (continuous_snd.comp continuous_subtype_val))))).isClosed
  have hG₂ : IsClosed G₂ := (isCompact_range ((continuous_inl.comp hl).prodMk
    (continuous_inr.comp ht))).isClosed
  have hG₃ : IsClosed G₃ := (isCompact_range ((continuous_inr.comp ht).prodMk
    (continuous_inl.comp hl))).isClosed
  have heq : {x : (B ⊕ C) × (B ⊕ C) | q x.1 = q x.2} = D ∪ G₁ ∪ G₂ ∪ G₃ := by
    ext ⟨u, v⟩
    constructor
    · intro h
      change q u = q v at h
      rcases u with x | c <;> rcases v with x' | c'
      · rcases hbb x x' h with rfl | ⟨a, a', rfl, rfl, he⟩
        · exact Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨(a, a'), he⟩, rfl⟩))
      · obtain ⟨a, rfl, rfl⟩ := hbr x c' h
        exact Or.inl (Or.inr ⟨a, rfl⟩)
      · obtain ⟨a, rfl, rfl⟩ := hbr x' c h.symm
        exact Or.inr ⟨a, rfl⟩
      · obtain rfl := hrr h
        exact Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
    · rintro (((⟨s, hs⟩ | ⟨⟨⟨a, a'⟩, he⟩, hs⟩) | ⟨a, hs⟩) | ⟨a, hs⟩) <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      · rfl
      · change b (l a) = b (l a')
        rw [hcomm, hcomm]
        exact congrArg r he
      · exact hcomm a
      · exact (hcomm a).symm
  rw [heq]
  exact ((hD.union hG₁).union hG₂).union hG₃

end Explicit

section TopCat

open CategoryTheory.Limits.Types

lemma types_inl_inl_of_isPushout {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPushout t l r b) (hl : Function.Injective l)
    (x x' : X₃) (he : b x = b x') :
    x = x' ∨ ∃ a a', l a = x ∧ l a' = x' ∧ t a = t a' := by
  have hf := h.flip
  have : Mono l := (mono_iff_injective l).2 hl
  let e := IsColimit.coconePointUniqueUpToIso hf.isColimit (Pushout.isColimitCocone l t)
  have he1 : ∀ y, e.hom (b y) = Pushout.inl l t y := fun y =>
    ConcreteCategory.congr_hom
      (IsColimit.comp_coconePointUniqueUpToIso_hom hf.isColimit (Pushout.isColimitCocone l t)
        WalkingSpan.left) y
  have h2 : (Quot.mk _ (Sum.inl x) : Pushout l t) = Quot.mk _ (Sum.inl x') := by
    have := congrArg e.hom he
    rw [he1, he1] at this
    exact this
  rw [Pushout.quot_mk_eq_iff, Pushout.inl_rel'_inl_iff] at h2
  rcases h2 with rfl | ⟨a, a', hta, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, a', rfl, rfl, hta⟩

variable {A B C P : TopCat.{u}} {t : A ⟶ C} {l : A ⟶ B} {r : C ⟶ P} {b : B ⟶ P}

/-- **Attaching compact Hausdorff spaces**: a pushout in `TopCat` of compact Hausdorff `B`, `C`
along an injective map from a compact space `A` into `B` is compact Hausdorff. -/
theorem compact_t2_of_isPushout (h : IsPushout t l r b) [CompactSpace A] [CompactSpace B]
    [T2Space B] [CompactSpace C] [T2Space C] (hl : Function.Injective l) :
    CompactSpace P ∧ T2Space P := by
  have hT := h.map (forget TopCat.{u})
  have hl' : Function.Injective ((forget TopCat.{u}).map l) := hl
  have hpb := Types.isPullback_of_isPushout hT.flip hl'
  rw [Types.isPullback_iff] at hpb
  have hrr : Function.Injective ((forget TopCat.{u}).map r) :=
    Types.pushoutCocone_inr_injective_of_isColimit hT.flip.isColimit hl'
  refine compact_t2_of_attach (l := l) (t := t) (b := b) (r := r) l.hom.continuous
    t.hom.continuous b.hom.continuous r.hom.continuous
    (fun a => (ConcreteCategory.congr_hom h.w a).symm) (fun p => ?_) (fun F hb hr => ?_)
    (fun x x' he => types_inl_inl_of_isPushout hT hl' x x' he)
    (fun x c he => by
      obtain ⟨a, h1, h2⟩ := hpb.2.2 x c he
      exact ⟨a, h1, h2⟩) hrr
  · rcases Types.eq_or_eq_of_isPushout hT p with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩
    · exact Or.inl ⟨x, hx⟩
  · refine (TopCat.isClosed_iff_of_isColimit _ h.isColimit F).2 ?_
    rintro (_ | _ | _)
    · change IsClosed ((t ≫ r) ⁻¹' F)
      exact hr.preimage t.hom.continuous
    · exact hr
    · exact hb

end TopCat

end Attach

end StableAdams.GammaSpaceHomotopyTheory

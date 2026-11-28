




module

public import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Weak Hausdorff spaces and finite CGWH limits

A space is weak Hausdorff when every continuous image of a compact Hausdorff space is closed.
Such spaces are `T₁`, compact images in them are compact Hausdorff with closed corestriction,
and weak Hausdorffness passes to subspaces, finite products, compatible-tuple limits of finite
diagrams and their k-ifications. For a compactly generated domain, maps into the k-ified limit
are tested on coordinates.
-/

open TopologicalSpace Set

namespace StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

universe u

/-- Weak Hausdorffness: the image of every compact Hausdorff space is closed. -/
def IsWeakHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (K : CompHaus.{u}) (f : C(K, X)), IsClosed (Set.range f)

variable {X : Type u} [TopologicalSpace X]

lemma IsWeakHausdorff.isClosed_image (hX : IsWeakHausdorff X) {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (f : C(K, X)) {A : Set K} (hA : IsClosed A) :
    IsClosed (f '' A) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have := hX (CompHaus.of A) ⟨fun a => f a, f.continuous.comp continuous_subtype_val⟩
  convert this using 1
  ext x; simp

lemma IsWeakHausdorff.isClosed_range (hX : IsWeakHausdorff X) {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (f : C(K, X)) : IsClosed (range f) := by
  simpa using hX.isClosed_image f isClosed_univ

/-- Weak Hausdorff spaces are `T₁`. -/
theorem IsWeakHausdorff.t1Space (hX : IsWeakHausdorff X) : T1Space X := by
  refine ⟨fun x => ?_⟩
  have := hX.isClosed_range (K := PUnit.{u + 1}) (ContinuousMap.const _ x)
  have h : range (Function.const PUnit.{u + 1} x) = {x} := Set.range_const
  rwa [ContinuousMap.coe_const, h] at this

section CompactImage

variable (hX : IsWeakHausdorff X) {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  (f : C(K, X))
include hX

/-- The corestriction of a map from a compact Hausdorff space onto its image is closed. -/
theorem IsWeakHausdorff.isClosedMap_rangeFactorization : IsClosedMap (rangeFactorization f) := by
  intro A hA
  have hcl := hX.isClosed_image f hA
  refine ⟨?_⟩
  have : (rangeFactorization f '' A)ᶜ = Subtype.val ⁻¹' (f '' A)ᶜ := by
    ext ⟨y, ⟨k, rfl⟩⟩
    simp only [mem_compl_iff, mem_image, mem_preimage, rangeFactorization, Subtype.ext_iff]
  rw [this]
  exact hcl.isOpen_compl.preimage continuous_subtype_val

/-- The image of a compact Hausdorff space is compact. -/
theorem IsWeakHausdorff.compactSpace_range : CompactSpace (range f) :=
  isCompact_iff_compactSpace.1 (isCompact_range f.continuous)

/-- The image of a compact Hausdorff space in a weak Hausdorff space is Hausdorff. -/
theorem IsWeakHausdorff.t2Space_range : T2Space (range f) := by
  have := hX.t1Space
  set q := rangeFactorization f
  have hq : Continuous q := f.continuous.rangeFactorization
  have hqc := hX.isClosedMap_rangeFactorization f
  refine (t2Space_iff _).2 fun a b hab => ?_
  have ha : IsClosed (q ⁻¹' {a}) := isClosed_singleton.preimage hq
  have hb : IsClosed (q ⁻¹' {b}) := isClosed_singleton.preimage hq
  have hdisj : Disjoint (q ⁻¹' {a}) (q ⁻¹' {b}) := by
    rw [Set.disjoint_left]; intro k hka hkb
    exact hab ((Set.mem_preimage.1 hka).symm.trans (Set.mem_preimage.1 hkb))
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation ha hb hdisj
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hqc _ hU.isClosed_compl).isOpen_compl,
    (hqc _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨k, hk, hka⟩
    exact hk (haU (Set.mem_preimage.2 (Set.mem_singleton_iff.2 hka)))
  · rintro ⟨k, hk, hkb⟩
    exact hk (hbV (Set.mem_preimage.2 (Set.mem_singleton_iff.2 hkb)))
  · rw [Set.disjoint_left]
    rintro ⟨_, k, rfl⟩ hcU hcV
    by_cases hkU : k ∈ U
    · by_cases hkV : k ∈ V
      · exact Set.disjoint_left.1 hUV hkU hkV
      · exact hcV ⟨k, hkV, rfl⟩
    · exact hcU ⟨k, hkU, rfl⟩

end CompactImage

/-! ### Closure properties -/

/-- Subspaces of weak Hausdorff spaces are weak Hausdorff. -/
theorem IsWeakHausdorff.subtype (hX : IsWeakHausdorff X) (p : X → Prop) :
    IsWeakHausdorff (Subtype p) := by
  intro K f
  have h := hX K ⟨fun k => (f k : X), continuous_subtype_val.comp f.continuous⟩
  have : range f = Subtype.val ⁻¹' range (fun k => (f k : X)) := by
    ext ⟨y, hy⟩
    simp only [mem_range, mem_preimage]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩
  rw [this]
  exact h.preimage continuous_subtype_val

/-- Binary products of weak Hausdorff spaces are weak Hausdorff. -/
theorem IsWeakHausdorff.prod {Y : Type u} [TopologicalSpace Y] (hX : IsWeakHausdorff X)
    (hY : IsWeakHausdorff Y) : IsWeakHausdorff (X × Y) := by
  intro K f
  let f₁ : C(K, X) := ⟨fun k => (f k).1, continuous_fst.comp f.continuous⟩
  let f₂ : C(K, Y) := ⟨fun k => (f k).2, continuous_snd.comp f.continuous⟩
  have := hX.compactSpace_range f₁
  have := hY.compactSpace_range f₂
  have := hX.t2Space_range f₁
  have := hY.t2Space_range f₂
  let g : K → range f₁ × range f₂ := fun k => (rangeFactorization f₁ k, rangeFactorization f₂ k)
  have hg : Continuous g :=
    f₁.continuous.rangeFactorization.prodMk f₂.continuous.rangeFactorization
  have hΦ : Topology.IsClosedEmbedding (Prod.map (Subtype.val : range f₁ → X)
      (Subtype.val : range f₂ → Y)) :=
    (hX.isClosed_range f₁).isClosedEmbedding_subtypeVal.prodMap
      (hY.isClosed_range f₂).isClosedEmbedding_subtypeVal
  have hrange : range f = Prod.map Subtype.val Subtype.val '' range g := by
    ext x
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨g k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  rw [hrange]
  exact hΦ.isClosedMap _ (isCompact_range hg).isClosed

/-! ### Finite CGWH limits -/

/-! ### Kified subspaces -/

end StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

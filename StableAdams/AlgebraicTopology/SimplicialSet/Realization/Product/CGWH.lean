module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Presentable.IsDiscrete
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.UniformSpace.Uniformizable
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compactly generated weak Hausdorff spaces and finite limits of realizations

* `IsWeakHausdorff X`: every image of a compact Hausdorff space (in universe `u`) is closed.
* `weakHausdorff`: the corresponding property of compactly generated spaces, and
  `CGWH := weakHausdorff.FullSubcategory`.
* Weak Hausdorffness passes to embedded subspaces, arbitrary products, kification and
  homeomorphic spaces; hence compactly generated limits (of size `u`) of weak Hausdorff spaces are
  weak Hausdorff, `CGWH` has finite limits and they are computed in `CompactlyGenerated`.
* `realCGWH : SSet ⥤ CGWH` (realizations are Hausdorff) preserves finite limits; for every finite
  diagram the canonical comparison `|lim D| ⟶ lim_CGWH |D|` is a homeomorphism, natural in `D`.
-/

open CategoryTheory Limits Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

/-- A space is **weak Hausdorff** if the image of every continuous map from a compact Hausdorff
space (in universe `u`) is closed. -/
def IsWeakHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (K : CompHaus.{u}) (f : C(K, X)), IsClosed (Set.range f)

section Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Hausdorff spaces are weak Hausdorff. -/
lemma isWeakHausdorff_of_t2 [T2Space X] : IsWeakHausdorff X := fun _ f =>
  (isCompact_range f.continuous).isClosed

/-- Weak Hausdorffness passes along embeddings. -/
lemma IsWeakHausdorff.of_isEmbedding {e : X → Y} (he : IsEmbedding e) (hY : IsWeakHausdorff Y) :
    IsWeakHausdorff X := by
  intro K f
  have h := hY K ⟨e ∘ f, he.continuous.comp f.continuous⟩
  have : Set.range f = e ⁻¹' Set.range (e ∘ f) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨k, he.injective hk⟩
  rw [this, he.isClosed_iff]
  exact ⟨_, h, rfl⟩

/-- Weak Hausdorffness is invariant under homeomorphisms. -/
lemma IsWeakHausdorff.of_homeomorph (e : X ≃ₜ Y) (hX : IsWeakHausdorff X) : IsWeakHausdorff Y :=
  hX.of_isEmbedding e.symm.isEmbedding

/-- In a weak Hausdorff space points are closed. -/
lemma IsWeakHausdorff.isClosed_singleton (hX : IsWeakHausdorff X) (x : X) :
    IsClosed ({x} : Set X) := by
  have h := hX (CompHaus.of (ULift.{u} PUnit)) ⟨fun _ => x, continuous_const⟩
  have : Set.range (fun _ : ULift.{u} PUnit => x) = {x} := Set.range_const
  rw [← this]
  exact (by simpa using h)

/-- **Compact images in a weak Hausdorff space are Hausdorff.** -/
lemma IsWeakHausdorff.t2Space_range (hX : IsWeakHausdorff X) {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (f : C(K, X)) : T2Space (Set.range f) := by
  refine ⟨fun a b hab => ?_⟩
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hP : IsClosed (f ⁻¹' {a.1}) := (hX.isClosed_singleton a.1).preimage f.continuous
  have hQ : IsClosed (f ⁻¹' {b.1}) := (hX.isClosed_singleton b.1).preimage f.continuous
  have hPQ : Disjoint (f ⁻¹' {a.1}) (f ⁻¹' {b.1}) := by
    rw [Set.disjoint_left]
    intro k hk hk'
    exact hab' (hk.symm.trans hk')
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := normal_separation hP hQ hPQ
  have hA : IsClosed (f '' Uᶜ) := by
    have hc : IsClosed (Uᶜ : Set K) := hU.isClosed_compl
    have : CompactSpace (Uᶜ : Set K) := isCompact_iff_compactSpace.1 hc.isCompact
    have h := hX (CompHaus.of (Uᶜ : Set K)) ⟨fun k => f k.1, f.continuous.comp continuous_subtype_val⟩
    have e : Set.range (fun k : (Uᶜ : Set K) => f k.1) = f '' Uᶜ := by
      ext x; simp
    rw [← e]; exact h
  have hB : IsClosed (f '' Vᶜ) := by
    have hc : IsClosed (Vᶜ : Set K) := hV.isClosed_compl
    have : CompactSpace (Vᶜ : Set K) := isCompact_iff_compactSpace.1 hc.isCompact
    have h := hX (CompHaus.of (Vᶜ : Set K)) ⟨fun k => f k.1, f.continuous.comp continuous_subtype_val⟩
    have e : Set.range (fun k : (Vᶜ : Set K) => f k.1) = f '' Vᶜ := by
      ext x; simp
    rw [← e]; exact h
  refine ⟨Subtype.val ⁻¹' (f '' Uᶜ)ᶜ, Subtype.val ⁻¹' (f '' Vᶜ)ᶜ,
    hA.isOpen_compl.preimage continuous_subtype_val, hB.isOpen_compl.preimage continuous_subtype_val,
    ?_, ?_, ?_⟩
  · rintro ⟨k, hk, hka⟩
    exact hk (hPU hka)
  · rintro ⟨k, hk, hkb⟩
    exact hk (hQV hkb)
  · rw [Set.disjoint_left]
    rintro ⟨z, k, rfl⟩ h1 h2
    have hkU : k ∈ U := by
      by_contra hk; exact h1 ⟨k, hk, rfl⟩
    have hkV : k ∈ V := by
      by_contra hk; exact h2 ⟨k, hk, rfl⟩
    exact Set.disjoint_left.1 hUV hkU hkV

/-- **Products of weak Hausdorff spaces are weak Hausdorff.** -/
lemma isWeakHausdorff_pi {ι : Type u} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)]
    (hZ : ∀ i, IsWeakHausdorff (Z i)) : IsWeakHausdorff (∀ i, Z i) := by
  intro K f
  let fi : ∀ i, C(K, Z i) := fun i => ⟨fun k => f k i, (continuous_apply i).comp f.continuous⟩
  let C : ∀ i, Set (Z i) := fun i => Set.range (fi i)
  have hC : ∀ i, T2Space (C i) := fun i => (hZ i).t2Space_range (fi i)
  let S : Set (∀ i, Z i) := Set.univ.pi C
  have hS : IsClosed S := isClosed_set_pi fun i _ => hZ i K (fi i)
  let φ : S → ∀ i, C i := fun s i => ⟨s.1 i, s.2 i (Set.mem_univ i)⟩
  have hφ : IsEmbedding φ := by
    refine ⟨?_, fun s t h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))⟩
    have hc : Continuous φ := continuous_pi fun i =>
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
    refine IsInducing.of_comp hc (continuous_pi fun i => continuous_subtype_val.comp
      (continuous_apply i)) ?_
    exact IsInducing.subtypeVal
  have : T2Space S := hφ.t2Space
  let f' : K → S := fun k => ⟨f k, fun i _ => ⟨k, rfl⟩⟩
  have hf' : Continuous f' := f.continuous.subtype_mk _
  have hcl : IsClosed (Set.range f') := (isCompact_range hf').isClosed
  have e : Set.range f = Subtype.val '' Set.range f' := by
    ext x; simp [f']
  rw [e]
  exact hS.isClosedMap_subtype_val _ hcl

/-- **Kification preserves weak Hausdorffness.** -/
lemma IsWeakHausdorff.kSpace (hX : IsWeakHausdorff X) : IsWeakHausdorff (KSpace X) := by
  intro K f
  have h := hX K ⟨fun k => (f k : X), (continuous_ofKSpace X).comp f.continuous⟩
  exact h.preimage (continuous_ofKSpace X)

end Topology


/-! ### The category CGWH -/

/-- The weak Hausdorff compactly generated spaces. -/
def weakHausdorff : ObjectProperty CompactlyGenerated.{u, u} := fun X => IsWeakHausdorff X

/-- **The category of compactly generated weak Hausdorff spaces**, a full subcategory of
compactly generated spaces. -/
abbrev CGWH := weakHausdorff.{u}.FullSubcategory

instance : weakHausdorff.{u}.IsClosedUnderIsomorphisms where
  of_iso e h := IsWeakHausdorff.of_homeomorph (CompactlyGenerated.homeoOfIso e) h

/-- **Compactly generated limits of weak Hausdorff spaces are weak Hausdorff.** -/
lemma weakHausdorff_limit {J : Type u} [SmallCategory J] (F : J ⥤ CompactlyGenerated.{u, u})
    (hF : ∀ j, weakHausdorff (F.obj j)) : weakHausdorff (limit F) := by
  let G := F ⋙ CompactlyGenerated.compactlyGeneratedToTop
  let eT : limit G ≅ (TopCat.limitCone G).pt :=
    (limit.isLimit G).conePointUniqueUpToIso (TopCat.limitConeIsLimit G)
  have h1 : IsWeakHausdorff (TopCat.limitCone G).pt :=
    (isWeakHausdorff_pi fun j => hF j).of_isEmbedding IsEmbedding.subtypeVal
  let LG : TopCat.{u} := limit G
  have h2 : IsWeakHausdorff LG := h1.of_homeomorph (TopCat.homeoOfIso eT.symm)
  have h3 : weakHausdorff (CGLimits.kFunctor.obj (limit G)) := h2.kSpace
  exact weakHausdorff.prop_of_iso (CGLimits.limitIsoK F).symm h3

instance isClosedUnderLimitsOfShape_weakHausdorff (J : Type u) [SmallCategory J] :
    weakHausdorff.{u}.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le X := by
    rintro ⟨h⟩
    exact weakHausdorff.prop_of_iso
      ((limit.isLimit h.diag).conePointUniqueUpToIso h.isLimit)
      (weakHausdorff_limit h.diag h.prop_diag_obj)

instance : weakHausdorff.{u}.IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ :=
    ObjectProperty.IsClosedUnderLimitsOfShape.of_equivalence (AsSmall.equiv.{0, 0, u} (C := J)).symm

/-- `CGWH` has finite limits. -/
instance : HasFiniteLimits CGWH.{u} := inferInstance

/-- Finite limits in `CGWH` are computed in compactly generated spaces. -/
instance : PreservesFiniteLimits weakHausdorff.{u}.ι := inferInstance

/-! ### Realization into CGWH -/

/-- **Geometric realization valued in CGWH** (realizations are Hausdorff). -/
noncomputable def realCGWH : SSet.{u} ⥤ CGWH.{u} :=
  weakHausdorff.lift CGLimits.realCG fun K => isWeakHausdorff_of_t2 (X := |K|)

/-- The CGWH realization followed by the inclusion is the compactly generated realization. -/
noncomputable def realCGWHCompι : realCGWH.{u} ⋙ weakHausdorff.ι ≅ CGLimits.realCG.{u} :=
  weakHausdorff.liftCompιIso _ _

instance : PreservesFiniteLimits realCGWH.{u} where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J (realCGWH.{u} ⋙ weakHausdorff.ι) :=
      preservesLimitsOfShape_of_natIso realCGWHCompι.symm
    exact preservesLimitsOfShape_of_reflects_of_preserves realCGWH weakHausdorff.ι

/-! ### Transport to the legacy realization -/

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

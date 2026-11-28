module

public import StableAdams.Topology.Homotopy.MappingTorus.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Vertex and interior charts of the ordinary mapping torus

Only cylinder endpoints meet the vertex space. This gives ordinary product charts on the open
interval and a closed embedding of the vertex space, without any injectivity assumption on the
endomorphism.
-/

open Set Topology unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

private def normalize (z : X ⊕ (I × X)) : X ⊕ (I × X) := by
  classical
  exact z.elim Sum.inl fun (t, x) =>
    if t = 0 then Sum.inl x else if t = 1 then Sum.inl (f x) else Sum.inr (t, x)

private def readRep : Torus f → X ⊕ (I × X) :=
  Quot.lift (normalize f) (by
    classical
    rintro _ _ (⟨x⟩ | ⟨x⟩)
    · simp [normalize]
    · simp [normalize, one_ne_zero])

private theorem vertex_injective : Function.Injective (vertex f) := by
  intro x y h
  exact Sum.inl_injective (congrArg (readRep f) h)

private theorem cylinder_preimage_vertex (s : Set X) :
    (cylinder f) ⁻¹' (vertex f '' s) =
      ({0} : Set I) ×ˢ s ∪ ({1} : Set I) ×ˢ (f ⁻¹' s) := by
  classical
  ext ⟨t, x⟩
  change (∃ y ∈ s, vertex f y = cylinder f (t, x)) ↔
    (t = 0 ∧ x ∈ s) ∨ (t = 1 ∧ f x ∈ s)
  by_cases h₀ : t = 0
  · subst t
    rw [cylinder_zero]
    simp [zero_ne_one, (vertex_injective f).eq_iff]
  · by_cases h₁ : t = 1
    · subst t
      rw [cylinder_one]
      simp [one_ne_zero, (vertex_injective f).eq_iff]
    · simp only [h₀, h₁, false_and, or_false]
      refine iff_false_intro ?_
      rintro ⟨y, _, hy⟩
      have e := congrArg (readRep f) hy
      change Sum.inl y = normalize f (Sum.inr (t, x)) at e
      simp [normalize, h₀, h₁] at e

/-- The vertex space is closed in the ordinary mapping torus. -/
theorem vertex_isClosedEmbedding : IsClosedEmbedding (vertex f) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (vertex f).continuous (vertex_injective f) ?_
  intro s hs
  apply isQuotientMap_quot_mk.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  exact ⟨by change IsClosed (vertex f ⁻¹' (vertex f '' s))
            simpa only [preimage_image_eq _ (vertex_injective f)] using hs,
    by change IsClosed ((cylinder f) ⁻¹' (vertex f '' s))
       rw [cylinder_preimage_vertex]
       exact (isClosed_singleton.prod hs).union
         (isClosed_singleton.prod (hs.preimage f.continuous))⟩

/-- A cylinder point away from the ends has a unique cylinder representative. -/
theorem cylinder_eq_of_interior {t : I} (h₀ : t ≠ 0) (h₁ : t ≠ 1) {x : X}
    {z : I × X} (e : cylinder f (t, x) = cylinder f z) : (t, x) = z := by
  classical
  obtain ⟨s, y⟩ := z
  have h := congrArg (readRep f) e
  change normalize f (Sum.inr (t, x)) = normalize f (Sum.inr (s, y)) at h
  simp only [normalize, Sum.elim_inr, ite_eq_right h₀, ite_eq_right h₁] at h
  by_cases k₀ : s = 0
  · simp [k₀] at h
  · by_cases k₁ : s = 1
    · simp [k₁] at h
    · exact Sum.inr_injective (by simpa only [ite_eq_right k₀, ite_eq_right k₁] using h)

/-- An interior cylinder point does not meet the vertex space. -/
theorem not_vertex_of_interior {t : I} (h₀ : t ≠ 0) (h₁ : t ≠ 1) (x y : X) :
    vertex f y ≠ cylinder f (t, x) := by
  classical
  intro e
  have h := congrArg (readRep f) e
  change Sum.inl y = normalize f (Sum.inr (t, x)) at h
  simp [normalize, h₀, h₁] at h

/-- For a set of cylinder points away from the endpoints, its image is open (respectively closed)
whenever the original set is open (respectively closed) in the full cylinder. -/
private theorem preimage_image_cylinder {s : Set (I × X)}
    (hs : ∀ z ∈ s, z.1 ≠ 0 ∧ z.1 ≠ 1) :
    Quot.mk (Seam f) ⁻¹' (cylinder f '' s) = Sum.inr '' s := by
  ext z
  constructor
  · rintro ⟨⟨t, x⟩, ht, he⟩
    obtain ⟨h₀, h₁⟩ := hs _ ht
    cases z with
    | inl y => exact (not_vertex_of_interior f h₀ h₁ x y he.symm).elim
    | inr w => exact ⟨(t, x), ht, congrArg Sum.inr (cylinder_eq_of_interior f h₀ h₁ he)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- The image of an open subset of the interior cylinder is open in the mapping torus. -/
theorem cylinder_isOpen_image {s : Set (I × X)} (hs : IsOpen s)
    (hi : ∀ z ∈ s, z.1 ≠ 0 ∧ z.1 ≠ 1) : IsOpen (cylinder f '' s) := by
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  rw [preimage_image_cylinder f hi]
  exact isOpenMap_inr s hs

/-- The image of a closed subset of the full cylinder that avoids both ends is closed in the
mapping torus. -/
theorem cylinder_isClosed_image {s : Set (I × X)} (hs : IsClosed s)
    (hi : ∀ z ∈ s, z.1 ≠ 0 ∧ z.1 ≠ 1) : IsClosed (cylinder f '' s) := by
  apply isQuotientMap_quot_mk.isClosed_preimage.mp
  rw [preimage_image_cylinder f hi]
  exact isClosedMap_inr s hs

/-- Any open subinterval of the interior cylinder retains its product topology. -/
def cylinderChart {s : Set (I × X)} (hs : IsOpen s)
    (hi : ∀ z ∈ s, z.1 ≠ 0 ∧ z.1 ≠ 1) : s ≃ₜ (cylinder f '' s) := by
  let e : s → Torus f := fun z => cylinder f z
  have he : IsOpenEmbedding e := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((cylinder f).continuous.comp continuous_subtype_val)
    · rintro ⟨⟨t, x⟩, h⟩ ⟨z, _⟩ heq
      exact Subtype.ext (cylinder_eq_of_interior f (hi _ h).1 (hi _ h).2 heq)
    · intro u hu
      change IsOpen ((fun z : s => cylinder f z.val) '' u)
      rw [← image_image (cylinder f) (Subtype.val : s → I × X) u]
      exact cylinder_isOpen_image f (hs.isOpenMap_subtype_val _ hu)
        (by rintro _ ⟨z, _, rfl⟩; exact hi z z.property)
  exact he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    change range ((cylinder f : (I × X) → Torus f) ∘ Subtype.val (p := (· ∈ s))) = _
    rw [range_comp, Subtype.range_coe]))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.NatGrade
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubset
public import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The graded rigid image `d_I`

For a map `d : A → B` of pointed finite sets and a grade `I` on `A`,
`d_I(U) = {b₀} ∪ {b ∈ d(U) : b ≠ b₀, d⁻¹(b) ⊆ U ∪ I₀}` where `I₀` is the zero set of `I`.
It is pointed and monotone, hence induces functors on the direct and on the inverse wide
subcategories of the rigid category; these compose strictly, but do not in general assemble
into a functor on the whole rigid category.
-/

open CategoryTheory Finset

namespace StableAdams.SectionedFibrationClassification

variable {A B C : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The graded rigid image `d_I(U)`. -/
def rigidImage (d : A → B) (b₀ : B) (I : A → ℕ) (U : Finset A) : Finset B :=
  insert b₀ ((U.image d).filter fun b => b ≠ b₀ ∧ ∀ a, d a = b → a ∈ U ∨ I a = 0)

variable {d : A → B} {b₀ : B} {I : A → ℕ} {U V : Finset A}

lemma mem_rigidImage {b : B} :
    b ∈ rigidImage d b₀ I U ↔
      b = b₀ ∨ (b ≠ b₀ ∧ (∃ a ∈ U, d a = b) ∧ ∀ a, d a = b → a ∈ U ∨ I a = 0) := by
  simp only [rigidImage, mem_insert, mem_filter, mem_image]
  tauto

lemma base_mem_rigidImage : b₀ ∈ rigidImage d b₀ I U := mem_insert_self _ _

lemma rigidImage_mono (h : U ⊆ V) : rigidImage d b₀ I U ⊆ rigidImage d b₀ I V := by
  intro b hb
  rw [mem_rigidImage] at hb ⊢
  rcases hb with hb | ⟨hb, ⟨a, ha, rfl⟩, hall⟩
  · exact Or.inl hb
  · exact Or.inr ⟨hb, ⟨a, h ha, rfl⟩, fun a' ha' => (hall a' ha').imp_left (@h a')⟩

variable {a₀ : A}

lemma rigidImage_base (hd : d a₀ = b₀) : rigidImage d b₀ I {a₀} = {b₀} := by
  ext b
  rw [mem_rigidImage, mem_singleton]
  constructor
  · rintro (h | ⟨hb, ⟨a, ha, rfl⟩, -⟩)
    · exact h
    · rw [mem_singleton] at ha; subst ha; exact absurd hd hb
  · exact Or.inl

lemma rigidImage_id (hU : a₀ ∈ U) : rigidImage id a₀ I U = U := by
  ext b
  rw [mem_rigidImage]
  constructor
  · rintro (rfl | ⟨-, ⟨a, ha, rfl⟩, -⟩)
    · exact hU
    · exact ha
  · intro hb
    by_cases hb0 : b = a₀
    · exact Or.inl hb0
    · exact Or.inr ⟨hb0, ⟨b, hb, rfl⟩, fun a ha => Or.inl (by rw [← ha] at hb; exact hb)⟩

/-- Strict composition: `(c ∘ d)_I = c_J ∘ d_I` with `J = d_* I`; only `c` must be pointed. -/
lemma rigidImage_comp [Fintype B] {c₀ : C} (c : B → C) (hc : c b₀ = c₀) (I : NatGrade A a₀)
    (U : Finset A) :
    rigidImage (c ∘ d) c₀ I U = rigidImage c c₀ (NatGrade.push d b₀ I) (rigidImage d b₀ I U) := by
  ext u
  rw [mem_rigidImage, mem_rigidImage]
  by_cases hu : u = c₀
  · simp [hu]
  simp only [hu, false_or, ne_eq, not_false_eq_true, true_and, Function.comp_apply]
  constructor
  · rintro ⟨⟨t, htU, rfl⟩, hall⟩
    have hd : ∀ s, c s = c (d t) → s ≠ b₀ := fun s hs h => hu (by rw [← hs, h, hc])
    refine ⟨⟨d t, mem_rigidImage.2 (Or.inr ⟨hd _ rfl, ⟨t, htU, rfl⟩,
      fun t' ht' => hall t' (by rw [ht'])⟩), rfl⟩, fun s hs => ?_⟩
    by_cases hex : ∃ t' ∈ U, d t' = s
    · exact Or.inl (mem_rigidImage.2 (Or.inr ⟨hd s hs, hex,
        fun t' ht' => hall t' (by rw [ht', hs])⟩))
    · refine Or.inr ((NatGrade.push_eq_zero_iff _ _ (hd s hs)).2 fun t' ht' => ?_)
      exact (hall t' (by rw [ht', hs])).resolve_left fun h => hex ⟨t', h, ht'⟩
  · rintro ⟨⟨s, hs, rfl⟩, hall⟩
    have hs0 : s ≠ b₀ := by rintro rfl; exact hu hc
    obtain ⟨t, htU, rfl⟩ := ((mem_rigidImage.1 hs).resolve_left hs0).2.1
    refine ⟨⟨t, htU, rfl⟩, fun t' ht' => ?_⟩
    have hd' : d t' ≠ b₀ := fun h => hu (by rw [← ht', h, hc])
    rcases hall (d t') ht' with h | h
    · exact ((mem_rigidImage.1 h).resolve_left hd').2.2 t' rfl
    · exact Or.inr ((NatGrade.push_eq_zero_iff _ _ hd').1 h t' rfl)

/-! ### The induced functors on direct and inverse maps -/

namespace RigidSubset

variable {a₀ : A}

instance {S T : WideSubcategory (direct : MorphismProperty (RigidSubset A a₀))} :
    Subsingleton (S ⟶ T) where
  allEq f g := by
    apply WideSubcategory.hom_ext; apply hom_ext
    exact (f.property : f.hom.supp = _).trans (g.property : g.hom.supp = _).symm

instance {S T : WideSubcategory (inverse : MorphismProperty (RigidSubset A a₀))} :
    Subsingleton (S ⟶ T) where
  allEq f g := by
    apply WideSubcategory.hom_ext; apply hom_ext
    exact (f.property : f.hom.supp = _).trans (g.property : g.hom.supp = _).symm

/-- The rigid image of a pointed subset. -/
def image (d : A → B) (b₀ : B) (I : A → ℕ) (S : RigidSubset A a₀) : RigidSubset B b₀ :=
  ⟨rigidImage d b₀ I S.carrier, base_mem_rigidImage⟩

lemma image_comp [Fintype B] {c₀ : C} (c : B → C) (hc : c b₀ = c₀) (I : NatGrade A a₀)
    (S : RigidSubset A a₀) :
    image (c ∘ d) c₀ I S = image c c₀ (NatGrade.push d b₀ I) (image d b₀ I S) :=
  RigidSubset.ext (rigidImage_comp c hc I S.carrier)

/-! ### The two functors do not extend to the whole rigid category -/

end RigidSubset

end StableAdams.SectionedFibrationClassification

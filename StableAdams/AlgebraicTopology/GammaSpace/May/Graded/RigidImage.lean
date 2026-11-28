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
  ext z
  rw [mem_rigidImage, mem_rigidImage]
  by_cases hz : z = c₀
  · simp [hz]
  simp only [hz, false_or, ne_eq, not_false_eq_true, true_and, Function.comp_apply]
  -- fibre condition for a point `b` over `z`
  have key : ∀ b, c b = z →
      ((b ∈ rigidImage d b₀ I U ∨ NatGrade.push d b₀ I b = 0) ↔
        ∀ a, d a = b → a ∈ U ∨ I a = 0) := by
    intro b hbz
    have hb : b ≠ b₀ := by rintro rfl; exact hz (hbz.symm.trans hc)
    rw [NatGrade.push_eq_zero_iff _ _ hb, mem_rigidImage]
    simp only [hb, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact h
      · exact fun a ha => Or.inr (h a ha)
    · intro h
      by_cases hex : ∃ a ∈ U, d a = b
      · exact Or.inl ⟨hex, h⟩
      · refine Or.inr fun a ha => (h a ha).resolve_left fun haU => hex ⟨a, haU, ha⟩
  constructor
  · rintro ⟨⟨a, haU, rfl⟩, hall⟩
    refine ⟨⟨d a, ?_, rfl⟩, fun b hb => (key b hb).2 fun a' ha' => hall a' (by rw [ha', hb])⟩
    rw [mem_rigidImage]
    refine Or.inr ⟨fun h => hz (by rw [h, hc]), ⟨a, haU, rfl⟩, fun a' ha' => hall a' ?_⟩
    rw [ha']
  · rintro ⟨⟨b, hb, rfl⟩, hall⟩
    have hb0 : b ≠ b₀ := by rintro rfl; exact hz hc
    obtain ⟨a, haU, rfl⟩ : ∃ a ∈ U, d a = b := by
      rw [mem_rigidImage] at hb
      exact (hb.resolve_left hb0).2.1
    refine ⟨⟨a, haU, rfl⟩, fun a' ha' => (key (d a') ha').1 (hall (d a') ha') a' rfl⟩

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

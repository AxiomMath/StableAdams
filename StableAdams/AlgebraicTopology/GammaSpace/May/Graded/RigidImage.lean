module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.NatGrade
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubset
public import Mathlib.CategoryTheory.Widesubcategory
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Shuffle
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

export StableAdams.GammaSpaceHomotopyTheory (rigidImage mem_rigidImage base_mem_rigidImage
  rigidImage_mono rigidImage_base rigidImage_id)

variable {d : A → B} {b₀ : B} {a₀ : A}

/-- Strict composition: `(c ∘ d)_I = c_J ∘ d_I` with `J = d_* I`; only `c` must be pointed. -/
lemma rigidImage_comp [Fintype B] {c₀ : C} (c : B → C) (hc : c b₀ = c₀) (I : NatGrade A a₀)
    (U : Finset A) :
    rigidImage (c ∘ d) c₀ I U = rigidImage c c₀ (NatGrade.push d b₀ I) (rigidImage d b₀ I U) :=
  GammaSpaceHomotopyTheory.rigidImage_comp_of_zero_iff c hc _
    (fun _ hb => NatGrade.push_eq_zero_iff _ _ hb) U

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

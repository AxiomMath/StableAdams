module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.Basic
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identifications in the retractive rigid quotient

The pushout `Q = E_A ⊔_L B` is computed levelwise as a pushout of types along an injection. Hence:

* `types_inl_eq_inl_iff` (generic): in a pushout of types along an injection `f`, `inl x = inl y` iff `x = y` or both
  come from `S` with equal images under `g`;
* **`quotMap_eq_iff`**: two simplices of `E_A` become equal in `Q` iff they are equal or both lie in `L` with equal
  projections;
* **`quotMap_eq_quotSec_iff`**: a simplex of `E_A` lands in the zero section of `Q` iff it lies in `L` (over the
  given base simplex).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

theorem types_inl_eq_inl_iff {S X₁ X₂ : Type u} {f : S ⟶ X₁} {g : S ⟶ X₂} [Mono f] {c : PushoutCocone f g}
    (hc : IsColimit c) (x y : X₁) :
    c.inl x = c.inl y ↔ x = y ∨ ∃ a b, g a = g b ∧ x = f a ∧ y = f b := by
  let e := IsColimit.coconePointUniqueUpToIso hc (Types.Pushout.isColimitCocone f g)
  have he : ∀ z, e.hom (c.inl z) = Types.Pushout.inl f g z := fun z =>
    ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom hc _ WalkingSpan.left) z
  have hinj : Function.Injective e.hom := (mono_iff_injective e.hom).1 inferInstance
  rw [← hinj.eq_iff, he, he]
  change (Quot.mk _ (Sum.inl x) : Types.Pushout f g) = Quot.mk _ (Sum.inl y) ↔ _
  rw [Types.Pushout.quot_mk_eq_iff, Types.Pushout.inl_rel'_inl_iff]
  simp only [exists_prop]

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n)) (k : ℕ)

theorem isPushout_level : IsPushout ((collapseUnion I A).ι.app (op ⦋k⦌)) ((unionRetr I A).app (op ⦋k⦌))
    ((quotMap I A).app (op ⦋k⦌)) ((quotSec I A).app (op ⦋k⦌)) :=
  (IsPushout.of_hasPushout (collapseUnion I A).ι (unionRetr I A)).map ((evaluation _ _).obj (op ⦋k⦌))

instance mono_union_level : Mono ((collapseUnion I A).ι.app (op ⦋k⦌)) :=
  (mono_iff_injective _).2 Subtype.val_injective

/-- **Identifications in `Q`.** -/
theorem quotMap_eq_iff (x y : EA I A _⦋k⦌) :
    (quotMap I A).app _ x = (quotMap I A).app _ y ↔
      x = y ∨ (x ∈ (collapseUnion I A).obj (op ⦋k⦌) ∧ y ∈ (collapseUnion I A).obj (op ⦋k⦌) ∧
        (rigidRetrGL A ∅).app _ x = (rigidRetrGL A ∅).app _ y) := by
  refine (types_inl_eq_inl_iff (isPushout_level I A k).isColimit x y).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact ⟨a.2, b.2, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩

/-- **The zero section of `Q`.** -/
theorem quotMap_eq_quotSec_iff (x : EA I A _⦋k⦌) (b : BB I _⦋k⦌) :
    (quotMap I A).app _ x = (quotSec I A).app _ b ↔
      x ∈ (collapseUnion I A).obj (op ⦋k⦌) ∧ (rigidRetrGL A ∅).app _ x = b := by
  refine (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (isPushout_level I A k).isColimit
    Subtype.val_injective x b).trans ⟨?_, ?_⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a.2, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl, rfl⟩

variable {I}

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

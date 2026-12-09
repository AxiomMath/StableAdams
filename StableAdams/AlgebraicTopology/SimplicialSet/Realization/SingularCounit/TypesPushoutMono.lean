module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Limits.Types.Pushouts

@[expose] public section

open CategoryTheory Limits

universe u

namespace StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient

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

end StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient

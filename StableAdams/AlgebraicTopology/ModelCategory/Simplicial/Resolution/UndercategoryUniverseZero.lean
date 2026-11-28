module

public import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Undercategories as categories of elements

`elementsEquiv' Φ d`: for a functor `Φ : P ⥤ Q` and an object `d` of `Q`, the category of elements
of `Φ ⋙ Hom(d, -)` is equivalent to the undercategory `d ↓ Φ` (`StructuredArrow d Φ`), in any
universes.
-/

open CategoryTheory Limits MorphismProperty Opposite
  MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SpecialComma

/-! ### Generic: comma categories as categories of elements -/

/-- `(Φ ⋙ Hom(d, -)).Elements ≌ (d ↓ Φ)` (any universes). -/
def elementsEquiv' {P Q : Type*} [Category P] [Category Q] (Φ : P ⥤ Q) (d : Q) :
    (Φ ⋙ coyoneda.obj (op d)).Elements ≌ StructuredArrow d Φ where
  functor :=
    { obj x := StructuredArrow.mk (x.2 : d ⟶ Φ.obj x.1)
      map f := StructuredArrow.homMk f.1 f.2 }
  inverse :=
    { obj X := (Φ ⋙ coyoneda.obj (op d)).elementsMk X.right X.hom
      map g := ⟨g.right, StructuredArrow.w g⟩ }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    apply Functor.Elements.hom_ext
    change (f ≫ 𝟙 _).1 = (𝟙 _ ≫ f).1
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
    ext; simp)
  functor_unitIso_comp _ := by
    ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SpecialComma

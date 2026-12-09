module

public import Mathlib.CategoryTheory.Grothendieck
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v w

variable {B : Type u} [Category.{v} B] {F : B ⥤ Cat.{w, u}}

private theorem hom_eq_from_source_heq {C : Type*} [Category C] {A A' Q : C}
    (e : A = A') {f : A ⟶ Q} {g : A' ⟶ Q} (h : HEq f g) :
    f = eqToHom e ≫ g := by
  subst A'
  simpa only [eqToHom_refl, Category.id_comp] using eq_of_heq h

theorem groth_comp_from_transport {X Y Z Z' : Grothendieck F}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z') (e : Z = Z')
    (hb : HEq h.base (f.base ≫ g.base))
    (hf : HEq h.fiber (((F.map g.base).toFunctor).map f.fiber ≫ g.fiber)) :
    h = f ≫ g ≫ eqToHom e := by
  subst Z'
  have hb' : h.base = f.base ≫ g.base := eq_of_heq hb
  simp only [eqToHom_refl, Category.comp_id]
  have he : ((F.map h.base).toFunctor.obj X.fiber) =
      (F.map g.base).toFunctor.obj ((F.map f.base).toFunctor.obj X.fiber) := by
    simp only [hb', CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]
  have hv : h.fiber = eqToHom he ≫ ((F.map g.base).toFunctor).map f.fiber ≫ g.fiber :=
    hom_eq_from_source_heq he hf
  apply Grothendieck.ext _ _ hb'
  rw [Grothendieck.comp_fiber, hv, ← Category.assoc, eqToHom_trans]

end StableAdams.EvenPicardSpectrum.MayRectification

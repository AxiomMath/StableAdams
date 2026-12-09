module

public import Mathlib.CategoryTheory.Grothendieck
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory

namespace StableAdams.EvenPicardSpectrum.MayRectification

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem groth_chart_square {C : Type*} [Category C] (F : C ⥤ Cat)
    {a b : C} (d : a ⟶ b) {U U' : F.obj a} {V V' : F.obj b}
    (i : U ⟶ U') (j : V ⟶ V')
    (f : (F.map d).toFunctor.obj U ⟶ V)
    (g : (F.map d).toFunctor.obj U' ⟶ V')
    (h : f ≫ j = (F.map d).toFunctor.map i ≫ g) :
    (⟨d, f⟩ : (Grothendieck.ι F a).obj U ⟶ (Grothendieck.ι F b).obj V) ≫
        (Grothendieck.ι F b).map j =
      (Grothendieck.ι F a).map i ≫
        (⟨d, g⟩ : (Grothendieck.ι F a).obj U' ⟶ (Grothendieck.ι F b).obj V') := by
  let I := Grothendieck.ι F b
  let t := Grothendieck.ιNatTrans (F := F) d
  have factor {Y : F.obj a} {Z : F.obj b} (k : (F.map d).toFunctor.obj Y ⟶ Z) :
      (⟨d, k⟩ : (Grothendieck.ι F a).obj Y ⟶ I.obj Z) = t.app Y ≫ I.map k := by
    apply Grothendieck.ext _ _ (Category.comp_id d).symm
    simp [t, I, Grothendieck.ιNatTrans, Grothendieck.ι, Grothendieck.comp, eqToHom_map]
  have natural : (Grothendieck.ι F a).map i ≫ t.app U' =
      t.app U ≫ I.map ((F.map d).toFunctor.map i) := t.naturality i
  calc
    _ = t.app U ≫ I.map (f ≫ j) := by
      rw [factor f, Category.assoc, I.map_comp]
    _ = t.app U ≫ I.map ((F.map d).toFunctor.map i ≫ g) := by rw [h]
    _ = _ := by
      rw [I.map_comp, ← Category.assoc, ← natural, Category.assoc, ← factor g]

end StableAdams.EvenPicardSpectrum.MayRectification

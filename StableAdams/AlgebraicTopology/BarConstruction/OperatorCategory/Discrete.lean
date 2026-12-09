module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.TotalBar

@[expose] public section

/-!
# The ordinary (discrete) operator category and the bar `T_B Y` of a strict diagram

For an ordinary category `B`, `discCat B` has operators the morphisms of `B` in every degree
(constant restriction, tag the identity). A strict diagram `Y : B ⥤ SSet` is a module `ofFunctor Y`,
so `T_B Y = TBar (ofFunctor Y)` (`TB`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

variable (B : Type u) [Category.{u} B]

/-- **The discrete operator category of an ordinary category.** -/
def discCat : DegCat B where
  H _ a b := a ⟶ b
  res _ f := f
  ident _ a := 𝟙 a
  comp f g := f ≫ g
  tag f := f
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  res_id _ := rfl
  res_comp _ _ _ := rfl
  res_ident _ _ := rfl
  res_comp_hom _ _ _ := rfl
  tag_res _ _ := rfl
  tag_ident _ _ := rfl
  tag_comp _ _ := rfl

variable {B}

/-- **A strict diagram as a module over the discrete operator category.** -/
def ofFunctor (Y : B ⥤ SSet.{u}) : DMod (discCat B) where
  X b := Y.obj b
  act := fun {q} {_ _} f y => (Y.map f).app (op ⦋q⦌) y
  act_natural θ f y := NatTrans.naturality_apply (Y.map f) θ.op y
  act_ident := fun {q} {a} y =>
    congrArg (fun k : Y.obj a ⟶ Y.obj a => k.app (op ⦋q⦌) y) (Y.map_id a)
  act_comp := fun {q} {a b c} f g y =>
    congrArg (fun k : Y.obj a ⟶ Y.obj c => k.app (op ⦋q⦌) y) (Y.map_comp (X := a) (Y := b) (Z := c) f g)

/-- `T_B Y`. -/
abbrev TB (Y : B ⥤ SSet.{u}) : SSet.{u} := TBar (ofFunctor Y)

end StableAdams.SectionedFibrationClassification.OpRec

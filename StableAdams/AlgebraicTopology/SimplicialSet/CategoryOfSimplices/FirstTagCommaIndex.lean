module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagCommaProjections
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.SectionedFibrationClassification.CommaRect

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u
variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B) (b : B)

abbrev FirstCommaOver (x : CostructuredArrow (firstTag π) b) :=
  StructuredArrow x (firstCommaFunctor π b)

def simplexDimension (L : SSet.{u}) : simplexCategoryOf L ⥤ SimplexCategoryᵒᵖ :=
  ULiftHom.down ⋙ CategoryOfElements.π L

def firstCommaDimension :
    ((firstCommaFunctor π b ⋙ CostructuredArrow.proj (firstTag π) b) ⋙ simplexDimension K) ≅
      simplexDimension (LB π b) :=
  eqToIso (by rw [firstCommaFunctor_proj]; rfl)

variable {x : CostructuredArrow (firstTag π) b}

def firstCommaIndex (z : FirstCommaOver π b x) :
    ((simplexDimension (LB π b)).obj z.right).unop ⟶ ((simplexDimension K).obj x.left).unop :=
  ((simplexDimension K).map z.hom.left ≫ (firstCommaDimension π b).hom.app z.right).unop

def firstCommaStartArrow (z : FirstCommaOver π b x) :
    (commaLabel b (firstTag π)).obj x ⟶
      (((pullback.snd π (fgt b)).app (ULiftHom.objDown z.right).1) (ULiftHom.objDown z.right).2).obj 0 :=
  (commaLabel b (firstTag π)).map z.hom ≫ eqToHom (firstCommaFunctor_over π b z.right)

theorem firstCommaProjection_restriction (z : FirstCommaOver π b x) :
    K.map (firstCommaIndex π b z).op (ULiftHom.objDown x.left).2 =
      (pullback.fst π (fgt b)).app (ULiftHom.objDown z.right).1 (ULiftHom.objDown z.right).2 := by
  let h := firstCommaFunctor_left π b z.right
  let f := z.hom.left ≫ eqToHom h
  have hf : (simplexDimension K).map f = (firstCommaIndex π b z).op := by
    dsimp only [f]
    rw [Functor.map_comp, eqToHom_map]
    simp only [firstCommaIndex, firstCommaDimension, eqToIso.hom, eqToHom_app]
    rfl
  rw [← hf]
  exact CategoryOfElements.map_snd f.down

theorem firstCommaIndex_natural {z z' : FirstCommaOver π b x} (f : z ⟶ z') :
    ((simplexDimension (LB π b)).map f.right).unop ≫ firstCommaIndex π b z =
      firstCommaIndex π b z' := by
  apply congrArg Quiver.Hom.unop
  change ((simplexDimension K).map z.hom.left ≫ (firstCommaDimension π b).hom.app z.right) ≫
    (simplexDimension (LB π b)).map f.right =
      (simplexDimension K).map z'.hom.left ≫ (firstCommaDimension π b).hom.app z'.right
  rw [Category.assoc, ← (firstCommaDimension π b).hom.naturality, ← Category.assoc]
  exact congrArg (fun h => (simplexDimension K).map h.left ≫
    (firstCommaDimension π b).hom.app z'.right) (StructuredArrow.w f)

end StableAdams.EvenPicardSpectrum.MayRectification

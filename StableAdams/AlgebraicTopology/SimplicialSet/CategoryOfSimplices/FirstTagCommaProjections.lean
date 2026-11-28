module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagComma
import Aesop.Main
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMapOnChains
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B)

theorem firstTag_obj_eq (s : simplexCategoryOf K) :
    (firstTag π).obj s = (π.app s.objDown.1 s.objDown.2).obj 0 := by
  let c := ComposableArrows.mk₀ s
  exact (congrArg (fun d => d.obj 0) (firstTag_onChain π c)).trans
    (congrArg (π.app s.objDown.1 s.objDown.2).obj (firstIndices_zero c))

open Limits StableAdams.SectionedFibrationClassification.CommaRect StableAdams.GammaSpaceHomotopyTheory.CostructuredArrowNerve StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

def simplexElem {n : ℕ} (s : K _⦋n⦌) : simplexCategoryOf K :=
  ULiftHom.objUp (K.elementsMk (op ⦋n⦌) s)

def commaLabel (b : B) {C : Type u} [SmallCategory C] (F : C ⥤ B) :
    CostructuredArrow F b ⥤ Over b where
  obj x := Over.mk x.hom
  map a := Over.homMk (F.map a.left) (CostructuredArrow.w a)

private theorem nerveMap_inj {C D : Type u} [SmallCategory C] [SmallCategory D]
    {F G : C ⥤ D} (h : nerveMap.{u,u} F = nerveMap G) : F = G :=
  congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective (X := Cat.of C) (Y := Cat.of D)
    (a₁ := F.toCatHom) (a₂ := G.toCatHom) h)

private theorem lbcaIso_proj (b : B) {C : Type u} [SmallCategory C] (F : C ⥤ B) :
    (LBCAIso F b).hom ≫ nerveMap (CostructuredArrow.proj F b) = pullback.fst (nerveMap.{u,u} F) (fgt b) := by
  ext U t
  rfl

private theorem lbcaIso_label (b : B) {C : Type u} [SmallCategory C] (F : C ⥤ B) :
    (LBCAIso F b).hom ≫ nerveMap (commaLabel b F) = pullback.snd (nerveMap.{u,u} F) (fgt b) := by
  ext U t
  obtain ⟨⟨n⟩⟩ := U
  obtain ⟨β, ht⟩ := exists_ofPair (nerveMap.{u,u} F) t
  rw [ht]
  let x := (pullback.fst (nerveMap.{u,u} F) (fgt b)).app _ t
  exact (congrArg (fun T => T ⋙ commaLabel b F) (toCAs_ofPair F x β)).trans
    (show toCA F x β ⋙ commaLabel b F = _ from rfl |>.trans (snd_ofPair (nerveMap.{u,u} F) x β).symm)

theorem firstCommaFunctor_proj (b : B) :
    firstCommaFunctor π b ⋙ CostructuredArrow.proj (firstTag π) b =
      simplexCategoryMap (pullback.fst π (fgt b)) := by
  apply nerveMap_inj
  rw [nerveMap_comp, nerveMap_firstCommaFunctor, Category.assoc, lbcaIso_proj,
    firstCommaMap, pullback.lift_fst]

theorem firstCommaFunctor_label (b : B) :
    firstCommaFunctor π b ⋙ commaLabel b (firstTag π) =
      simplexCategoryMap (pullback.snd π (fgt b)) ⋙ firstTag (𝟙 (nerve (Over b))) := by
  apply nerveMap_inj
  rw [nerveMap_comp, nerveMap_firstCommaFunctor, Category.assoc, lbcaIso_label,
    firstCommaMap, pullback.lift_snd, nerveMap_comp, nerveMap_firstTag, Category.comp_id,
    firstVertexMap_natural]

theorem firstCommaFunctor_left (b : B) (t : simplexCategoryOf (LB π b)) :
    ((firstCommaFunctor π b).obj t).left = (simplexCategoryMap (pullback.fst π (fgt b))).obj t :=
  congrArg (fun F => F.obj t) (firstCommaFunctor_proj π b)

theorem firstCommaFunctor_over (b : B) (t : simplexCategoryOf (LB π b)) :
    (commaLabel b (firstTag π)).obj ((firstCommaFunctor π b).obj t) =
      ((pullback.snd π (fgt b)).app t.objDown.1 t.objDown.2).obj 0 :=
  (congrArg (fun F => F.obj t) (firstCommaFunctor_label π b)).trans
    (firstTag_obj_eq (𝟙 (nerve (Over b))) ((simplexCategoryMap (pullback.snd π (fgt b))).obj t))

end StableAdams.EvenPicardSpectrum.MayRectification

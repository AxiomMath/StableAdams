module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagCommaIndex
public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependVertex
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependContraction
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependChainNaturality
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependSimplex
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagCommaLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.SectionedFibrationClassification.CommaRect

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u
variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B) (b : B)
    (x : CostructuredArrow (firstTag π) b)

private def zeroFace (n : ℕ) := ⦋0⦌.const ⦋n⦌ 0

private def seedBase := K.map (zeroFace x.left.objDown.1.unop.len).op x.left.objDown.2

private def seedChain := ComposableArrows.mk₀ ((commaLabel b (firstTag π)).obj x)

private theorem seedCondition :
    π.app _ (seedBase π b x) = seedChain π b x ⋙ Over.forget b :=
  (π.naturality_apply (zeroFace x.left.objDown.1.unop.len).op _).trans
    (ComposableArrows.ext₀ (firstTag_obj_eq π x.left).symm)

private def seedSimplex := literalCommaSimplex π b _ _ (seedCondition π b x)

private def seedOver : FirstCommaOver π b x :=
  firstCommaZeroLift π b (simplexElem (seedSimplex π b x)) (zeroFace _)
    (literalCommaSimplex_fst π b _ _ (seedCondition π b x)).symm rfl
    (congrArg (fun A : ComposableArrows (Over b) 0 => A.obj 0)
      (literalCommaSimplex_snd π b _ _ (seedCondition π b x))).symm

private def prependOver (z : FirstCommaOver π b x) : FirstCommaOver π b x :=
  firstCommaZeroLift π b (simplexElem (commaPrependSimplex π b z))
    (prependZero (firstCommaIndex π b z)) (commaPrependSimplex_fst π b z).symm rfl
    (congrArg (fun A => A.obj 0) (commaPrependSimplex_snd π b z)).symm

private theorem zeroFace_prependZero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    zeroFace (m+1) ≫ prependZero θ = zeroFace n := rfl

private theorem prependSimplex_head (z : FirstCommaOver π b x) :
    (LB π b).map (zeroFace _).op (commaPrependSimplex π b z) = seedSimplex π b x := by
  apply ext_simplex π
  · erw [NatTrans.naturality_apply, commaPrependSimplex_fst]
    unfold commaPrependBase
    erw [← K.map_comp_apply]
    exact (literalCommaSimplex_fst π b _ _ (seedCondition π b x)).symm
  · erw [NatTrans.naturality_apply, commaPrependSimplex_snd]
    exact (ComposableArrows.ext₀ rfl).trans
      (literalCommaSimplex_snd π b _ _ (seedCondition π b x)).symm

private theorem prependSimplex_restrict {z z' : FirstCommaOver π b x} (f : z ⟶ z') :
    (LB π b).map (extendZero ((simplexDimension (LB π b)).map f.right).unop).op
      (commaPrependSimplex π b z) = commaPrependSimplex π b z' := by
  let φ := ((simplexDimension (LB π b)).map f.right).unop
  apply ext_simplex π
  · erw [NatTrans.naturality_apply, commaPrependSimplex_fst, commaPrependSimplex_fst]
    unfold commaPrependBase
    erw [← K.map_comp_apply]
    exact congrArg (fun g => K.map g.op x.left.objDown.2)
      ((extendZero_prependZero φ _).trans (congrArg prependZero (firstCommaIndex_natural π b f)))
  · erw [NatTrans.naturality_apply, commaPrependSimplex_snd, commaPrependSimplex_snd]
    exact commaPrependOver_naturality π b f

private theorem seedOver_index : firstCommaIndex π b (seedOver π b x) = zeroFace _ := by
  apply firstCommaZeroLift_index

private theorem prependOver_index (z : FirstCommaOver π b x) :
    firstCommaIndex π b (prependOver π b x z) = prependZero (firstCommaIndex π b z) := by
  apply firstCommaZeroLift_index

private def tailMap (z : FirstCommaOver π b x) : prependOver π b x z ⟶ z :=
  firstCommaHomOfIndex π b (simplexElemArrow (SimplexCategory.δ 0) (commaPrependSimplex_tail π b z))
    (by rw [prependOver_index]; exact succ_prependZero _)

private def headMap (z : FirstCommaOver π b x) : prependOver π b x z ⟶ seedOver π b x :=
  firstCommaHomOfIndex π b (simplexElemArrow (zeroFace _) (prependSimplex_head π b x z))
    (by rw [prependOver_index, seedOver_index]; rfl)

private def prependMap {z z' : FirstCommaOver π b x} (f : z ⟶ z') :
    prependOver π b x z ⟶ prependOver π b x z' :=
  firstCommaHomOfIndex π b (simplexElemArrow _ (prependSimplex_restrict π b x f))
    (by rw [prependOver_index, prependOver_index]
        exact (extendZero_prependZero _ _).trans (congrArg prependZero (firstCommaIndex_natural π b f)))

private theorem extendZero_id (m : ℕ) : extendZero (𝟙 ⦋m⦌) = 𝟙 ⦋m+1⦌ := by
  ext i : 3
  exact Fin.cases rfl (fun _ => rfl) i

private theorem extendZero_comp {l m n : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    extendZero (φ ≫ θ) = extendZero φ ≫ extendZero θ := by
  ext i : 3
  exact Fin.cases rfl (fun _ => rfl) i

private theorem firstCommaHom_ext {z z' : FirstCommaOver π b x} {a a' : z ⟶ z'}
    (h : ((simplexDimension (LB π b)).map a.right).unop =
         ((simplexDimension (LB π b)).map a'.right).unop) : a = a' :=
  StructuredArrow.hom_ext a a' (simplexDimension_injective (Quiver.Hom.unop_inj h))

private def prependFunctor : FirstCommaOver π b x ⥤ FirstCommaOver π b x where
  obj := prependOver π b x
  map := prependMap π b x
  map_id z := by
    apply firstCommaHom_ext
    exact extendZero_id _
  map_comp f g := by
    apply firstCommaHom_ext
    exact extendZero_comp _ _

private theorem succ_extendZero {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.δ 0 ≫ extendZero φ = φ ≫ SimplexCategory.δ 0 := by
  ext i : 3
  simp [SimplexCategory.δ, extendZero]

private def tailTransformation : prependFunctor π b x ⟶ 𝟭 _ where
  app := tailMap π b x
  naturality _ _ f := firstCommaHom_ext π b x (succ_extendZero
    (((simplexDimension (LB π b)).map f.right).unop))

private def headTransformation :
    prependFunctor π b x ⟶ (Functor.const _).obj (seedOver π b x) where
  app := headMap π b x
  naturality _ _ _ := firstCommaHom_ext π b x rfl

theorem firstComma_final : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.WContr (nerve (FirstCommaOver π b x)) :=
  nerve_weakly_contractible_of_prepend (seedOver π b x) (prependFunctor π b x)
    (tailTransformation π b x) (headTransformation π b x)

theorem firstVertexMap_WL : IsWL.{u} (nerveMap.{u,u} (firstTag π)) π (firstVertexMap K)
    (nerveMap_firstTag.{u} π).symm :=
  firstVertexMap_WL_of_final π (fun b x => firstComma_final π b x)

end StableAdams.EvenPicardSpectrum.MayRectification

module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B)

def firstIndices {n : ℕ} (c : ComposableArrows (simplexCategoryOf K) n) :
    ⦋n⦌ ⟶ ((c.obj 0).objDown.1).unop :=
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.β (c ⋙
    (ULiftHom.down : simplexCategoryOf K ⥤ K.Elements) ⋙ CategoryOfElements.π K)

theorem firstVertexMap_onChain {n : ℕ} (c : ComposableArrows (simplexCategoryOf K) n) :
    (firstVertexMap K).app (op ⦋n⦌) c =
      K.map (firstIndices c).op (c.obj 0).objDown.2 := rfl

theorem firstTag_onChain {n : ℕ} (c : ComposableArrows (simplexCategoryOf K) n) :
    c ⋙ firstTag π = (SimplexCategory.toCat.map (firstIndices c)).toFunctor ⋙
      π.app (c.obj 0).objDown.1 (c.obj 0).objDown.2 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (nerveMap_firstTag π) (op ⦋n⦌)) c
  exact h.trans (NatTrans.naturality_apply π (firstIndices c).op (c.obj 0).objDown.2)

theorem firstIndices_zero {n : ℕ} (c : ComposableArrows (simplexCategoryOf K) n) :
    (firstIndices c).toOrderHom 0 = 0 := by
  let d := c ⋙ (ULiftHom.down : simplexCategoryOf K ⥤ K.Elements) ⋙ CategoryOfElements.π K
  exact (StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.β_apply d 0).trans (congrArg
    (fun f : (d.obj 0).unop ⟶ (d.obj 0).unop ↦ f.toOrderHom 0)
    (StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.α_id d 0))

theorem firstIndices_edge {s t : simplexCategoryOf K} (f : s ⟶ t) :
    (firstIndices (ComposableArrows.mk₁ f)).toOrderHom (1 : Fin 2) =
      f.down.hom.unop.toOrderHom 0 := rfl

end StableAdams.EvenPicardSpectrum.MayRectification

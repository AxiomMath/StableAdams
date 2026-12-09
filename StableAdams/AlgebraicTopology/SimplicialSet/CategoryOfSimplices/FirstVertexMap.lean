module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.Undercategory
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

abbrev simplexCategoryOf (K : SSet.{u}) := ULiftHom.{u} K.Elements

def simplexNerveDown (K : SSet.{u}) : nerve (simplexCategoryOf K) ≅ nerve K.Elements where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x ⋙ ULiftHom.down
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x ⋙ ULiftHom.up
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

def simplexCategoryMap {K L : SSet.{u}} (f : K ⟶ L) :
    simplexCategoryOf K ⥤ simplexCategoryOf L :=
  ULiftHom.down ⋙ CategoryOfElements.map f ⋙ ULiftHom.up

/-- The opposite simplex category reads a chain at the first vertex of each of its terms. -/
def firstVertexMap (K : SSet.{u}) : nerve (simplexCategoryOf K) ⟶ K :=
  (simplexNerveDown K).hom ≫ SpecialCommaU.elToB K ≫ IndexBarU.ev K

theorem firstVertexMap_weak (K : SSet.{u}) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (firstVertexMap K) :=
  (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (simplexNerveDown K).hom).comp
    ((StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (SpecialCommaU.elToB K)).comp (IndexBarU.ev_weak K))

def edgeElement {K : SSet.{u}} (e : K _⦋1⦌) : simplexCategoryOf K :=
  ULiftHom.objUp (K.elementsMk (op ⦋1⦌) e)

def terminalVertexElement {K : SSet.{u}} (e : K _⦋1⦌) : simplexCategoryOf K :=
  ULiftHom.objUp (K.elementsMk (op ⦋0⦌) (K.δ 0 e))

def terminalVertexArrow {K : SSet.{u}} (e : K _⦋1⦌) :
    edgeElement e ⟶ terminalVertexElement e :=
  ⟨⟨(SimplexCategory.δ 0).op, rfl⟩⟩

theorem firstVertexMap_terminalVertexArrow {K : SSet.{u}} (e : K _⦋1⦌) :
    (firstVertexMap K).app (op ⦋1⦌) (ComposableArrows.mk₁ (terminalVertexArrow e)) = e := by
  let c := ComposableArrows.mk₁ (terminalVertexArrow e) ⋙
    (ULiftHom.down : simplexCategoryOf K ⥤ K.Elements) ⋙ CategoryOfElements.π K
  change K.map (StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.β c).op e = e
  have h : StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.β c = 𝟙 ⦋1⦌ := by
    ext i : 3
    fin_cases i <;> rfl
  exact (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ K.map f.op e) h).trans (by
    rw [op_id, K.map_id]
    rfl)

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B)

def firstTag : simplexCategoryOf K ⥤ B :=
  (nerveFunctor.{u, u}.preimage
    (show nerveFunctor.obj (Cat.of (simplexCategoryOf K)) ⟶ nerveFunctor.obj (Cat.of B)
      from firstVertexMap K ≫ π)).toFunctor

theorem nerveMap_firstTag : nerveMap (firstTag π) = firstVertexMap K ≫ π :=
  nerveFunctor.{u, u}.map_preimage
    (show nerveFunctor.obj (Cat.of (simplexCategoryOf K)) ⟶ nerveFunctor.obj (Cat.of B)
      from firstVertexMap K ≫ π)

end StableAdams.EvenPicardSpectrum.MayRectification

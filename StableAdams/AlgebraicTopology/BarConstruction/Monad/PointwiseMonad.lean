module

public import Mathlib.CategoryTheory.Monad.Algebra
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pointwise monads on functor categories, and the diagonal functor

* `pointwise J M`: a monad `M` on `C` acting objectwise on `J ⥤ C`;
* `toPW`: a diagram of `M`-algebras `J ⥤ M.Alg` is a `pointwise J M`-algebra (structure maps
  are natural because the transition maps are algebra maps);
* `diagFun C`: the diagonal `(Δᵒᵖ ⥤ sC) ⥤ sC` of bisimplicial objects, as a functor.
-/

open CategoryTheory

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW

variable (J : Type u') [Category.{v'} J] {C : Type u} [Category.{v} C] (M : Monad C)

/-- **The pointwise monad** on `J ⥤ C`. -/
def pointwise : Monad (J ⥤ C) where
  toFunctor := (Functor.whiskeringRight J C C).obj M.toFunctor
  η :=
    { app := fun F =>
        { app := fun j => M.η.app (F.obj j)
          naturality := fun _ _ f => M.η.naturality (F.map f) }
      naturality := fun _ _ φ => NatTrans.ext <| funext fun j => M.η.naturality (φ.app j) }
  μ :=
    { app := fun F =>
        { app := fun j => M.μ.app (F.obj j)
          naturality := fun _ _ f => M.μ.naturality (F.map f) }
      naturality := fun _ _ φ => NatTrans.ext <| funext fun j => M.μ.naturality (φ.app j) }
  assoc F := NatTrans.ext <| funext fun j => M.assoc (F.obj j)
  left_unit F := NatTrans.ext <| funext fun j => M.left_unit (F.obj j)
  right_unit F := NatTrans.ext <| funext fun j => M.right_unit (F.obj j)

@[simp] lemma pointwise_obj_obj (F : J ⥤ C) (j : J) :
    ((pointwise J M).obj F).obj j = M.obj (F.obj j) := rfl
@[simp] lemma pointwise_map_app {F G : J ⥤ C} (φ : F ⟶ G) (j : J) :
    ((pointwise J M).map φ).app j = M.map (φ.app j) := rfl
@[simp] lemma pointwise_η_app_app (F : J ⥤ C) (j : J) :
    ((pointwise J M).η.app F).app j = M.η.app (F.obj j) := rfl
@[simp] lemma pointwise_μ_app_app (F : J ⥤ C) (j : J) :
    ((pointwise J M).μ.app F).app j = M.μ.app (F.obj j) := rfl

/-- **A diagram of algebras is a pointwise algebra.** -/
def toPW : (J ⥤ M.Algebra) ⥤ (pointwise J M).Algebra where
  obj W :=
    { A := W ⋙ M.forget
      a :=
        { app := fun j => (W.obj j).a
          naturality := fun _ _ f => (W.map f).h }
      unit := NatTrans.ext <| funext fun j => (W.obj j).unit
      assoc := NatTrans.ext <| funext fun j => (W.obj j).assoc }
  map φ :=
    { f := Functor.whiskerRight φ M.forget
      h := NatTrans.ext <| funext fun j => (φ.app j).h }

@[simp] lemma toPW_obj_A (W : J ⥤ M.Algebra) : ((toPW J M).obj W).A = W ⋙ M.forget := rfl
@[simp] lemma toPW_obj_a_app (W : J ⥤ M.Algebra) (j : J) :
    ((toPW J M).obj W).a.app j = (W.obj j).a := rfl
@[simp] lemma toPW_map_f_app {W W' : J ⥤ M.Algebra} (φ : W ⟶ W') (j : J) :
    ((toPW J M).map φ).f.app j = (φ.app j).f := rfl

/-! ### The diagonal as a functor -/

variable (C) in
/-- **The diagonal** `(Δᵒᵖ ⥤ sC) ⥤ sC`. -/
def diagFun : (SimplexCategoryᵒᵖ ⥤ SimplicialObject C) ⥤ SimplicialObject C where
  obj F := StableAdams.GammaSpaceHomotopyTheory.diagonal F
  map φ := StableAdams.GammaSpaceHomotopyTheory.diagonalMap φ
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma diagFun_obj_obj (F : SimplexCategoryᵒᵖ ⥤ SimplicialObject C) (k : SimplexCategoryᵒᵖ) :
    ((diagFun C).obj F).obj k = (F.obj k).obj k := rfl
@[simp] lemma diagFun_map_app {F G : SimplexCategoryᵒᵖ ⥤ SimplicialObject C} (φ : F ⟶ G)
    (k : SimplexCategoryᵒᵖ) : ((diagFun C).map φ).app k = (φ.app k).app k := rfl

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW

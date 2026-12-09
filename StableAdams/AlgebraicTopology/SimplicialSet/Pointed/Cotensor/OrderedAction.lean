module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Unitor
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

def orderedTensor : List PtSSet.{u} → PtSSet.{u} := List.foldr smash ptS0

def evalAt {L : SSet.{u}} {A : PtSSet.{u}} (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U) :
    (ptCotensor L A).obj U ⟶ A.obj U :=
  ⟨fun f ↦ (f.app U (𝟙 _)).toFun t, rfl⟩

theorem evalAt_natural {L : SSet.{u}} {A : PtSSet.{u}} {U V : SimplexCategoryᵒᵖ}
    (θ : U ⟶ V) (t : (plus.obj L).obj U) (f : (ptCotensor L A).obj U) :
    (evalAt V (((plus.obj L).map θ).toFun t)).toFun (((ptCotensor L A).map θ).toFun f) =
      (A.map θ).toFun ((evalAt U t).toFun f) := by
  change (f.app V (𝟙 _ ≫ θ.unop)).toFun (((plus.obj L).map θ).toFun t) =
    (A.map θ).toFun ((f.app U (𝟙 _)).toFun t)
  simpa only [Category.id_comp, Category.comp_id] using f.nat θ (𝟙 _) t

def evalOrdered {L : SSet.{u}} (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U) :
    (xs : List PtSSet.{u}) → (orderedTensor (xs.map (ptCotensor L))).obj U ⟶ (orderedTensor xs).obj U :=
  List.rec (motive := fun xs ↦ (orderedTensor (xs.map (ptCotensor L))).obj U ⟶ (orderedTensor xs).obj U)
    (𝟙 _) (fun _ _ h ↦ PointedSmash.map (evalAt U t) h)

theorem evalOrdered_natural {L : SSet.{u}} {U V : SimplexCategoryᵒᵖ}
    (θ : U ⟶ V) (t : (plus.obj L).obj U) (xs : List PtSSet.{u})
    (x : (orderedTensor (xs.map (ptCotensor L))).obj U) :
    (evalOrdered V (((plus.obj L).map θ).toFun t) xs).toFun
        (((orderedTensor (xs.map (ptCotensor L))).map θ).toFun x) =
      ((orderedTensor xs).map θ).toFun ((evalOrdered U t xs).toFun x) := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    obtain ⟨f, g, rfl⟩ := PointedSmash.mk_surjective x
    change PointedSmash.mk
        ((evalAt V (((plus.obj L).map θ).toFun t)).toFun (((ptCotensor L A).map θ).toFun f))
        ((evalOrdered V (((plus.obj L).map θ).toFun t) xs).toFun
          (((orderedTensor (xs.map (ptCotensor L))).map θ).toFun g)) =
      PointedSmash.mk ((A.map θ).toFun ((evalAt U t).toFun f))
        (((orderedTensor xs).map θ).toFun ((evalOrdered U t xs).toFun g))
    rw [evalAt_natural θ, ih g]

def evaluateOrderedFamily {L : SSet.{u}} {xs : List PtSSet.{u}} {C : PtSSet.{u}}
    (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) :
    smash (plus.obj L) (orderedTensor (xs.map (ptCotensor L))) ⟶ C where
  app U := PointedSmash.lift (fun t x ↦ (F.app U).toFun (PointedSmash.mk t ((evalOrdered U t xs).toFun x)))
    (fun _ ↦ by rw [PointedSmash.mk_point_left]; exact (F.app U).map_point)
    (fun t ↦ by rw [(evalOrdered U t xs).map_point, PointedSmash.mk_point_right]; exact (F.app U).map_point)
  naturality {U V} θ := PointedSmash.hom_ext fun t x ↦ by
    change (F.app V).toFun (PointedSmash.mk (((plus.obj L).map θ).toFun t)
      ((evalOrdered V (((plus.obj L).map θ).toFun t) xs).toFun
        (((orderedTensor (xs.map (ptCotensor L))).map θ).toFun x))) =
      (C.map θ).toFun ((F.app U).toFun (PointedSmash.mk t ((evalOrdered U t xs).toFun x)))
    rw [evalOrdered_natural θ, ← app_naturality_toFun F θ]
    rfl

/-- The simultaneous parameter map for the actual ordered inputs. -/
def orderedAction {L : SSet.{u}} {xs : List PtSSet.{u}} {C : PtSSet.{u}}
    (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) :
    orderedTensor (xs.map (ptCotensor L)) ⟶ ptCotensor L C :=
  curryEquiv (evaluateOrderedFamily F)

theorem orderedAction_apply {L : SSet.{u}} {xs : List PtSSet.{u}} {C : PtSSet.{u}}
    (F : smash (plus.obj L) (orderedTensor xs) ⟶ C)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U)
    (x : (orderedTensor (xs.map (ptCotensor L))).obj U) :
    ((((orderedAction F).app U).toFun x).app U (𝟙 _)).toFun t =
      (F.app U).toFun (PointedSmash.mk t ((evalOrdered U t xs).toFun x)) := by
  unfold orderedAction
  rw [curry_app_app, op_id, map_id_toFun]
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification

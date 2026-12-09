module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.TupleEvaluation
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.HomExt
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

def indexedOrderedAction {L : SSet.{0}} (A : ι → PtSSet.{0}) (l : List ι) {C : PtSSet.{0}}
    (f : smash (plus.obj L) (orderedTensor (l.map A)) ⟶ C) :
    orderedTensor (l.map (fun i ↦ ptCotensor L (A i))) ⟶ ptCotensor L C :=
  let h : (l.map A).map (ptCotensor L) = l.map (fun i ↦ ptCotensor L (A i)) := List.map_map
  eqToHom (congrArg orderedTensor h.symm) ≫ orderedAction f

theorem indexedOrderedAction_eval {L : SSet.{0}} (A : ι → PtSSet.{0}) (l : List ι) {C : PtSSet.{0}}
    (f : smash (plus.obj L) (orderedTensor (l.map A)) ⟶ C)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U)
    (x : (orderedTensor (l.map (fun i ↦ ptCotensor L (A i)))).obj U) :
    ((((indexedOrderedAction A l f).app U).toFun x).app U (𝟙 _)).toFun t =
      (f.app U).toFun (PointedSmash.mk t ((indexEvalOrdered A U t l).toFun x)) := by
  let h : (l.map A).map (ptCotensor L) = l.map (fun i ↦ ptCotensor L (A i)) := List.map_map
  let z := (((eqToHom (congrArg orderedTensor h.symm)).app U).toFun x)
  exact (orderedAction_apply f U t z).trans
    (congrArg (fun y ↦ (f.app U).toFun (PointedSmash.mk t y)) (indexEvalOrdered_eq A U t l x))

theorem indexedOrderedAction_eval_packed {L : SSet.{0}} (A : ι → PtSSet.{0}) (l : List ι) {C : PtSSet.{0}}
    (f : smash (plus.obj L) (orderedTensor (l.map A)) ⟶ C)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U)
    (x : ∀ i, (ptCotensor L (A i)).obj U) (b : Bool) :
    ((((indexedOrderedAction A l f).app U).toFun
      (packedTensor (fun i ↦ ptCotensor L (A i)) U x b l)).app U (𝟙 _)).toFun t =
      (f.app U).toFun (PointedSmash.mk t
        (packedTensor A U (fun i ↦ (evalAt U t).toFun (x i)) b l)) :=
  (indexedOrderedAction_eval A l f U t _).trans
    (congrArg (fun y ↦ (f.app U).toFun (PointedSmash.mk t y)) (indexEvalOrdered_packed A U t x b l))

theorem indexedCotensor_hom_ext_packed {L : SSet.{0}} (A : ι → PtSSet.{0}) (l : List ι)
    (hl : l.Nodup) {C : PtSSet.{0}} (f g : orderedTensor (l.map A) ⟶ ptCotensor L C)
    (h : ∀ (U : SimplexCategoryᵒᵖ) (x : ∀ i, (A i).obj U) (t : (plus.obj L).obj U),
      let a := packedTensor A U x true l
      (((f.app U).toFun a).app U (𝟙 _)).toFun t = (((g.app U).toFun a).app U (𝟙 _)).toFun t) :
    f = g := by
  apply ptCotensor_hom_ext
  intro U z t
  obtain ⟨x, b, rfl⟩ := packedTensor_surjective A U l hl z
  cases b
  · rw [packedTensor_false, (f.app U).map_point, (g.app U).map_point]
  · exact h U x t

end StableAdams.EvenPicardSpectrum.MayRectification

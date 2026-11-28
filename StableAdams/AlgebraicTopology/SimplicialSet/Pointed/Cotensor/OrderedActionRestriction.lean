module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.OrderedAction
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.HomExt
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def orderedCotensorRestriction {L K : SSet.{0}} (α : K ⟶ L) :
    (xs : List PtSSet.{0}) →
      orderedTensor (xs.map (ptCotensor L)) ⟶ orderedTensor (xs.map (ptCotensor K)) :=
  List.rec (motive := fun xs ↦
    orderedTensor (xs.map (ptCotensor L)) ⟶ orderedTensor (xs.map (ptCotensor K)))
    (𝟙 _) (fun A _ f ↦ smashMap (cotensorRestriction α A) f)

theorem evalOrdered_restriction {L K : SSet.{0}} (α : K ⟶ L)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj K).obj U)
    (xs : List PtSSet.{0}) (x : (orderedTensor (xs.map (ptCotensor L))).obj U) :
    (evalOrdered U t xs).toFun (((orderedCotensorRestriction α xs).app U).toFun x) =
      (evalOrdered U (((plus.map α).app U).toFun t) xs).toFun x := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    obtain ⟨f, g, rfl⟩ := PointedSmash.mk_surjective x
    exact congrArg (PointedSmash.mk ((evalAt U (((plus.map α).app U).toFun t)).toFun f)) (ih g)

theorem orderedAction_restriction {L K : SSet.{0}} (α : K ⟶ L)
    {xs : List PtSSet.{0}} {C : PtSSet.{0}} (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) :
    orderedAction F ≫ cotensorRestriction α C =
      orderedCotensorRestriction α xs ≫ orderedAction (smashMap (plus.map α) (𝟙 _) ≫ F) := by
  apply ptCotensor_hom_ext
  intro U x t
  let t' := ((plus.map α).app U).toFun t
  let x' := ((orderedCotensorRestriction α xs).app U).toFun x
  let G := smashMap (plus.map α) (𝟙 (orderedTensor xs)) ≫ F
  change ((((orderedAction F).app U).toFun x).app U (𝟙 _)).toFun t' =
    ((((orderedAction G).app U).toFun x').app U (𝟙 _)).toFun t
  calc
    _ = (F.app U).toFun (PointedSmash.mk t' ((evalOrdered U t' xs).toFun x)) :=
      orderedAction_apply F U t' x
    _ = (G.app U).toFun (PointedSmash.mk t ((evalOrdered U t xs).toFun x')) :=
      congrArg (fun z ↦ (F.app U).toFun (PointedSmash.mk t' z)) (evalOrdered_restriction α U t xs x).symm
    _ = _ := (orderedAction_apply G U t x').symm

end StableAdams.EvenPicardSpectrum.MayRectification

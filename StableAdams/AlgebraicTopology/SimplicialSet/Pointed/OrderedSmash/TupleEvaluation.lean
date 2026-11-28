module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

def indexEvalOrdered {L : SSet.{0}} (A : ι → PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U) :
    (l : List ι) → (orderedTensor (l.map (fun i ↦ ptCotensor L (A i)))).obj U ⟶
      (orderedTensor (l.map A)).obj U :=
  List.rec (motive := fun l ↦ (orderedTensor (l.map (fun i ↦ ptCotensor L (A i)))).obj U ⟶
    (orderedTensor (l.map A)).obj U) (𝟙 _) (fun _ _ h ↦ PointedSmash.map (evalAt U t) h)

theorem indexEvalOrdered_packed {L : SSet.{0}} (A : ι → PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U)
    (x : ∀ i, (ptCotensor L (A i)).obj U) (b : Bool) (l : List ι) :
    (indexEvalOrdered A U t l).toFun
      (packedTensor (fun i ↦ ptCotensor L (A i)) U x b l) =
      packedTensor A U (fun i ↦ (evalAt U t).toFun (x i)) b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg (PointedSmash.mk ((evalAt U t).toFun (x i))) ih

theorem indexEvalOrdered_eq {L : SSet.{0}} (A : ι → PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U) (l : List ι) :
    let h : (l.map A).map (ptCotensor L) = l.map (fun i ↦ ptCotensor L (A i)) := List.map_map
    ∀ x : (orderedTensor (l.map (fun i ↦ ptCotensor L (A i)))).obj U,
      (evalOrdered U t (l.map A)).toFun (((eqToHom (congrArg orderedTensor h.symm)).app U).toFun x) =
        (indexEvalOrdered A U t l).toFun x := by
  induction l with
  | nil => intro h x; rfl
  | cons i l ih =>
    intro h x
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective x
    let h' : (l.map A).map (ptCotensor L) = l.map (fun i ↦ ptCotensor L (A i)) := List.map_map
    change (evalOrdered U t (A i :: l.map A)).toFun
        (((eqToHom (congrArg orderedTensor (congrArg (ptCotensor L (A i) :: ·) h'.symm))).app U).toFun
          (PointedSmash.mk a b)) = _
    rw [orderedTensor_cons_cast_mk (ptCotensor L (A i)) h'.symm U a b]
    exact congrArg (PointedSmash.mk ((evalAt U t).toFun a)) (ih b)

end StableAdams.EvenPicardSpectrum.MayRectification

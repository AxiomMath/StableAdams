module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

theorem indexedPointedAppend_packed (A : ι → PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (x : ∀ i, (A i).obj U) (b : Bool) (l r : List ι) :
    ((indexedPointedAppend A l r).app U).toFun (packedTensor A U x b (l ++ r)) =
      PointedSmash.mk (packedTensor A U x true l) (packedTensor A U x b r) := by
  induction l with
  | nil => exact orderedTensorAppend_nil_apply (r.map A) U _
  | cons i l ih =>
    let h : (l ++ r).map A = l.map A ++ r.map A := List.map_append
    let t := packedTensor A U x b (l ++ r)
    change (((orderedTensorAppend (r.map A) (A i :: l.map A)).hom.app U).toFun
      (((eqToHom (congrArg orderedTensor (congrArg (A i :: ·) h))).app U).toFun
        (PointedSmash.mk (x i) t))) = _
    let e := ((orderedTensorAppend (r.map A) (A i :: l.map A)).hom.app U).toFun
    let u := (((eqToHom (congrArg orderedTensor h)).app U).toFun t)
    let F := fun b ↦
      (((smashAssocIso (A i) (orderedTensor (l.map A)) (orderedTensor (r.map A))).inv.app U).toFun
        (PointedSmash.mk (x i) b))
    have h₁ := congrArg e (orderedTensor_cons_cast_mk (A i) h U (x i) t)
    have h₂ := orderedTensorAppend_cons_apply (A i) (l.map A) (r.map A) U (x i) u
    exact h₁.trans (h₂.trans ((congrArg F ih).trans rfl))

theorem indexedPointedFlat_packed (A : ι → PtSSet.{0}) (B : κ → List ι)
    (U : SimplexCategoryᵒᵖ) (x : ∀ i, (A i).obj U) (b : Bool) (l : List κ) :
    ((indexedPointedFlat A B l).app U).toFun (packedTensor A U x b (l.flatMap B)) =
      packedTensor (indexedBlock A B) U (fun j ↦ packedTensor A U x true (B j)) b l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    let t := packedTensor A U x b (B j ++ l.flatMap B)
    change ((smashMap (𝟙 (indexedBlock A B j)) (indexedPointedFlat A B l)).app U).toFun
      (((indexedPointedAppend A (B j) (l.flatMap B)).app U).toFun t) =
      PointedSmash.mk (packedTensor A U x true (B j))
        (packedTensor (indexedBlock A B) U (fun j ↦ packedTensor A U x true (B j)) b l)
    rw [indexedPointedAppend_packed]
    exact congrArg (PointedSmash.mk (packedTensor A U x true (B j))) ih

theorem indexedPointedMap_packed {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i)
    (U : SimplexCategoryᵒᵖ) (x : ∀ i, (A i).obj U) (b : Bool) (l : List ι) :
    ((indexedPointedMap f l).app U).toFun (packedTensor A U x b l) =
      packedTensor B U (fun i ↦ ((f i).app U).toFun (x i)) b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg (PointedSmash.mk (((f i).app U).toFun (x i))) ih

end StableAdams.EvenPicardSpectrum.MayRectification

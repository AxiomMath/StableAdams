module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.CompositeSorted
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.GradeCastMul
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.TransportedSingleton
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

set_option maxHeartbeats 750000 in
theorem mayOperatorBarRawLabelComp {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i k : Fin (q + 1)} (h : i ≤ k) (t : simplexParameter q)
    (j : {j : Fin ((ULift.down (mayOperatorBarTagAt X s k)).n + 1) // j ≠ 0}) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s (Fin.zero_le i))
    let e := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let I := toNG (mayOperatorBarGradeAt X s 0)
    let J := toNG (mayOperatorBarGradeAt X s i)
    let K := toNG (mayOperatorBarGradeAt X s k)
    let hd : NatGrade.push d.toFun 0 I = J :=
      (congrArg toNG (mayOperatorBarGradeAt_advance X s (Fin.zero_le i))).symm
    let he : NatGrade.push e.toFun 0 J = K :=
      (congrArg toNG (mayOperatorBarGradeAt_advance X s h)).symm
    let T := single j
    let S := pullback e.toFun 0 T
    let R := pullback d.toFun 0 S
    let a : FwdOb _ I := (mayOperatorBarEnrChain X s 0 t).obj 0
    let f : FwdMor _ J := KArrowCat.arr (mayOperatorBarEnrChain X s i t) 0 i (Fin.zero_le i)
    let g : FwdMor _ K := KArrowCat.arr (mayOperatorBarEnrChain X s k t) i k h
    let fg : FwdMor _ K := KArrowCat.arr (mayOperatorBarEnrChain X s k t) 0 k (Fin.zero_le k)
    let e₀ : mu J S = mu I R := (mu_pb d.toFun 0 hd S).symm
    let e₁ : mu K T = mu J S := (mu_pb e.toFun 0 he T).symm
    let P := selfEqDiscreteFixedSmash X
    let B := {l : Fin ((ULift.down (mayOperatorBarTagAt X s i)).n + 1) // l ≠ 0}
    let r : B → ℕ := fun l ↦ J l
    let ef : ((ordList S).map r).sum = mu J S := (mu_ordList S).symm
    let l₁ : ∀ l : B, P.M (r l) := fun l ↦ mcast (P := P) (mu_single' (I := J) l)
      (transportedLabel (blk d.toFun 0 l) (single l) (mu_pb d.toFun 0 hd (single l)) a f)
    let l₂ := transportedLabel S T e₁.symm f.tgtOb g
    let l₃ := transportedLabel R T (e₁.trans e₀).symm a fg
    let K₁ : P.M ((ordList S).map r).sum := orderedLabel (P := P) (r := r) l₁ (ordList S)
    let mul := nativeFixedLabelMul P (mu I R)
    mul (mcast (P := P) (maySortedBlockGrade (P := P) I d.toFun S) (sortLab (P := P) d.toFun S))
        (mcast (P := P) (e₁.trans e₀) l₃) =
      mul (mcast (P := P) (ef.trans e₀) K₁)
        (mcast (P := P) (e₁.trans e₀) l₂) := by
  intro d e I J K hd he T S R a f g fg e₀ e₁ P B r ef l₁ l₂ l₃ K₁ mul
  have hs : T.deg ≤ 1 := (deg_single j).le
  have h₂ := transportedLabel_small_target S T e₁.symm hs f.tgtOb g
  have h₃ := transportedLabel_small_target R T (e₁.trans e₀).symm hs a fg
  let hl := (mayInverseBlockRanks d.toFun hd S).trans (ef.trans e₀).symm
  have hf := tensor_transportedLabel_singleton d.toFun hd a f (ordList S) hl
  have hraw := mayOperatorBarSortedCompLabel X s h t T
  have hj : mcast (e₁.trans e₀) l₂ = mcast e₀ (InvLabT f.tgtOb S * mcast e₁ (g.compLabel T)) := by
    exact (congrArg (mcast (e₁.trans e₀)) h₂).trans (mcast_mul_after_inverse e₁ e₀ _ _)
  have hk : mcast (e₁.trans e₀) l₃ = InvLabT a R * mcast (e₁.trans e₀) (fg.compLabel T) := by
    exact (congrArg (mcast (e₁.trans e₀)) h₃).trans (mcast_mul_after_inverse (e₁.trans e₀) rfl _ _)
  have hs' := congrArg (mcast (P := P) (ef.trans e₀)) hf
  change mcast (P := P) (ef.trans e₀) K₁ = _ at hs'
  have hc := tensorLabel_compCasts (P := P) hl ef e₀ e₁
    (orderedLabel (P := P) (fun l : B ↦ InvLabT a (blk d.toFun 0 l)) (ordList S))
    (Gt (outCoord f).1 (ordList S)) (InvLabT f.tgtOb S) (g.compLabel T)
  rw [hj, hk, hs']
  exact hraw.trans hc.symm

end StableAdams.EvenPicardSpectrum.MayRectification

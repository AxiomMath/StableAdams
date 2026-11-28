module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.CompositeSorted
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.BlockOrder
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.GradeCastMul
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Composite
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.TransportedSingleton
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace
open StableAdams.SequentialMappingCone.OperadicTensor StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

set_option maxHeartbeats 700000 in
theorem mayOperatorBarRawLabelComp_in_fiber_order {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i k : Fin (q + 1)} (h : i ≤ k) (t : simplexParameter q)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s k)).n) :
    let n := (ULift.down (mayOperatorBarTagAt X s i)).n
    let j' := slotOrderIso (ULift.down (mayOperatorBarTagAt X s k)).n j
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s (Fin.zero_le i))
    let e := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let I := toNG (mayOperatorBarGradeAt X s 0)
    let J := toNG (mayOperatorBarGradeAt X s i)
    let K := toNG (mayOperatorBarGradeAt X s k)
    let hd : NatGrade.push d.toFun 0 I = J :=
      (congrArg (fun V ↦ toNG V) (mayOperatorBarGradeAt_advance X s (Fin.zero_le i))).symm
    let he : NatGrade.push e.toFun 0 J = K :=
      (congrArg (fun V ↦ toNG V) (mayOperatorBarGradeAt_advance X s h)).symm
    let T := single j'
    let S := pullback e.toFun 0 T
    let R := pullback d.toFun 0 S
    let a : FwdOb _ I := (mayOperatorBarEnrChain X s 0 t).obj 0
    let f : FwdMor _ J := KArrowCat.arr (mayOperatorBarEnrChain X s i t) 0 i (Fin.zero_le i)
    let g : FwdMor _ K := KArrowCat.arr (mayOperatorBarEnrChain X s k t) i k h
    let fg : FwdMor _ K := KArrowCat.arr (mayOperatorBarEnrChain X s k t) 0 k (Fin.zero_le k)
    let e₀ : mu J S = mu I R := (mu_pb d.toFun 0 hd S).symm
    let e₁ : mu K T = mu J S := (mu_pb e.toFun 0 he T).symm
    let P := selfEqDiscreteFixedSmash X
    let B := {u : Fin (n + 1) // u ≠ 0}
    let r₀ : B → ℕ := fun u ↦ J u
    let l := blkL e.toFun j
    let r : Fin n → ℕ := fun u ↦ J u.succ
    let l₁ : ∀ u : B, P.M (r₀ u) := fun u ↦ mcast (P := P) (mu_single' (I := J) u)
      (transportedLabel (blk d.toFun 0 u) (single u) (mu_pb d.toFun 0 hd (single u)) a f)
    let l₂ := transportedLabel S T e₁.symm f.tgtOb g
    let l₃ := transportedLabel R T (e₁.trans e₀).symm a fg
    ∃ ef : (l.map r).sum = mu J S,
      let mul := nativeFixedLabelMul P (l.map r).sum
      let a := (maySortedBlockGrade (P := P) I d.toFun S).trans (ef.trans e₀).symm
      let b := (e₁.trans e₀).trans (ef.trans e₀).symm
      mul (mcast (P := P) a (sortLab (P := P) d.toFun S)) (mcast (P := P) b l₃) =
        mul (orderedLabel (P := P) (r := r) (fun u ↦ l₁ (slotOrderIso n u)) l)
          (mcast (P := P) b l₂) := by
  intro n j' d e I J K hd he T S R a f g fg e₀ e₁ P B r₀ l r l₁ l₂ l₃
  have hOrd : ordList S = l.map (slotOrderIso n) := mayOrdList_block e.toFun e.map_zero j
  let ep : ((ordList S).map r₀).sum = (l.map r).sum :=
    congrArg List.sum ((congrArg (List.map r₀) hOrd).trans List.map_map)
  let ef : (l.map r).sum = mu J S := ep.symm.trans (mu_ordList S).symm
  have eLabel : mcast ep (orderedLabel l₁ (ordList S)) =
      orderedLabel (fun u ↦ l₁ (slotOrderIso n u)) l :=
    orderedLabel_map_from (slotOrderIso n) l₁ l (ordList S) hOrd ep
  refine ⟨ef, ?_⟩
  have eLabel' : mcast ((mu_ordList S).symm.trans e₀) (orderedLabel l₁ (ordList S)) =
      mcast (ef.trans e₀) (orderedLabel (fun u ↦ l₁ (slotOrderIso n u)) l) :=
    (mcast_trans ep (ef.trans e₀) _).symm.trans (congrArg (mcast (ef.trans e₀)) eLabel)
  let mul := nativeFixedLabelMul (selfEqDiscreteFixedSmash X) (mu I R)
  have hProd := (mayOperatorBarRawLabelComp X s h t j').trans
    (congrArg (fun v ↦ mul v (mcast (e₁.trans e₀) l₂)) eLabel')
  exact retagLabel_comp_to_middle_total (maySortedBlockGrade I d.toFun S)
    (e₁.trans e₀) (ef.trans e₀) (sortLab d.toFun S) l₃ l₂ _ hProd

end StableAdams.EvenPicardSpectrum.MayRectification

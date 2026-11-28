module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.SortingLabel
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.AtParameter
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.CompositeSorted
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberEnrichedChain
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.GradeCastHEq
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.CompositeFiberOrder
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PicardGammaSpace
open StableAdams.SequentialMappingCone.OperadicTensor
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

set_option maxHeartbeats 850000 in
theorem nativeMayActualSortLabel_product {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n)
    (z : simplexParameter t) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let β := α ≫ θ
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let J := blkL e.down.1 j
    let S := nativeMaySlotRank X s₁
    let m := (J.map S).sum
    let F := fun i ↦ nativeMayLabelAtParameter X β s (θ.toOrderHom 0) i
    let G : C(simplexParameter t, SM X m) := nativeMayLabelAtParameter X α s₁ (α.toOrderHom 0) j
    let V := nativeMayLabelAtParameter X β s (β.toOrderHom 0) j
    let hs := fun i ↦ mayOperatorBarFiberRank_target X θ s i
    let hm : (mayOperatorBarFiberRanks X s (β.toOrderHom 0) j).sum = m :=
      ((mayOperatorBarFiberRank_target X β s j).trans (nativeMayTwoStep_targetRank X θ α s j).symm).trans
        (mayOperatorBarFiberRank_target X α s₁ j).symm
    let P := selfEqDiscreteFixedSmash X
    let mul := nativeFixedLabelMul P m
    mul (nativeMayActualSortLabel X θ α s j) (mcast (P := P) hm (V z)) =
      mul (orderedLabel (P := P) (r := S) (fun i ↦ mcast (P := P) (hs i) (F i z)) J) (G z) := by
  intro s₁ β d e J S m F G V hs hm P mul
  let i := θ.toOrderHom 0
  let b := α.toOrderHom 0
  let k := θ.toOrderHom b
  let h := θ.toOrderHom.monotone (Fin.zero_le b)
  let z₁ := stdSimplex.map α.toOrderHom z
  let z₂ := stdSimplex.map θ.toOrderHom z₁
  let a := PicardOverBase.base.map (mayOperatorBarAdvance X s (Fin.zero_le i))
  let c := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
  let I := toNG (mayOperatorBarGradeAt X s 0)
  let I₁ := toNG (mayOperatorBarGradeAt X s i)
  let I₂ := toNG (mayOperatorBarGradeAt X s k)
  let T := mayOperatorBarFiberTarget X s k j
  let M : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s i)).n + 1)) 0 :=
    pullback c.toFun 0 T
  let R : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s 0)).n + 1)) 0 :=
    pullback a.toFun 0 M
  let h₁ : NatGrade.push a.toFun 0 I = I₁ :=
    (congrArg toNG (mayOperatorBarGradeAt_advance X s (Fin.zero_le i))).symm
  let h₂ : NatGrade.push c.toFun 0 I₁ = I₂ :=
    (congrArg toNG (mayOperatorBarGradeAt_advance X s h)).symm
  let a₀ : FwdOb P I := (mayOperatorBarEnrChain X s 0 z₂).obj 0
  let f : FwdMor P I₁ := KArrowCat.arr (mayOperatorBarEnrChain X s i z₂) 0 i (Fin.zero_le i)
  let g : FwdMor P I₂ := KArrowCat.arr (mayOperatorBarEnrChain X s k z₂) i k h
  let v : FwdMor P I₂ := KArrowCat.arr (mayOperatorBarEnrChain X s k z₂) 0 k (Fin.zero_le k)
  let b₀ := (mu_pb a.toFun 0 h₁ M).symm
  let b₁ := (mu_pb c.toFun 0 h₂ T).symm
  let Q := fun n : Fin (ULift.down (mayOperatorBarTagAt X s i)).n ↦ I₁ n.succ
  let L₁ : ∀ n, P.M (Q n) := fun n ↦
    let y := slotOrderIso _ n
    mcast (P := P) (mu_single' (I := I₁) y)
      (transportedLabel (blk a.toFun 0 y) (single y) (mu_pb a.toFun 0 h₁ (single y)) a₀ f)
  let L₂ := transportedLabel M T b₁.symm f.tgtOb g
  let L₃ := transportedLabel R T (b₁.trans b₀).symm a₀ v
  have hz : stdSimplex.map β.toOrderHom z = z₂ :=
    (stdSimplex.map_comp_apply α.toOrderHom θ.toOrderHom z).symm
  have hQ : ∀ n, Q n = S n := fun n ↦
    congrArg (fun (V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec _) ↦ V.1 n.succ) (mayOperatorBarGrade_restrict X θ s).symm
  have hM : (J.map Q).sum = (J.map S).sum := congrArg List.sum (List.map_congr_left fun n _ ↦ hQ n)
  obtain ⟨hf, raw⟩ := mayOperatorBarRawLabelComp_in_fiber_order X s h z₂ j
  let qSort := sortLab (P := P) (I := I) a.toFun M
  let kSort := (maySortedBlockGrade (P := P) I a.toFun M).trans (hf.trans b₀).symm
  let a' := mcast (P := P) kSort qSort
  let kEnd := (b₁.trans b₀).trans (hf.trans b₀).symm
  have ha : HEq a' (nativeMayActualSortLabel X θ α s j) := by
    exact (native_mcast_heq (P := P) kSort qSort).trans
      (native_mcast_heq (P := P) (nativeMaySortLabel_total_rank X θ α s j) qSort).symm
  have hL₁ : ∀ n, HEq (L₁ n) (mcast (P := P) (hs n) (F n z)) := by
    intro n
    let w := mayOperatorBarFiberLabel X s i n z₂
    let e₁ := (mayOperatorBarFiberRanks_sum X s i n).symm
    let e₂ := mu_single' (I := I₁) (slotOrderIso _ n)
    have read := nativeMayLabelAtParameter_read X β s i n z
    rw [hz] at read
    change F n z = mcast (P := P) e₁ w at read
    have hF := (native_mcast_heq (P := P) (hs n) (F n z)).symm
    exact (native_mcast_heq (P := P) e₂ w).trans
      ((native_mcast_heq (P := P) e₁ w).symm.trans ((heq_of_eq read.symm).trans hF))
  have hL₂ : HEq L₂ (G z) := by
    have read := nativeMayLabelAtParameter_read X α s₁ b j z
    have hraw := mayOperatorBarSecondFiberLabel X θ s b j z₁
    exact hraw.symm.trans ((native_mcast_heq (P := P) (mayOperatorBarFiberRanks_sum X s₁ b j).symm
      (mayOperatorBarFiberLabel X s₁ b j z₁)).symm.trans (heq_of_eq read.symm))
  have hL₃ : HEq L₃ (mcast (P := P) hm (V z)) := by
    have read := nativeMayLabelAtParameter_read X β s k j z
    rw [hz] at read
    have hraw := mayOperatorBarDirectFiberLabel X s h z₂ j (b₁.trans b₀).symm
    have hV := (native_mcast_heq (P := P) hm (V z)).symm
    exact (heq_of_eq hraw.symm).trans ((native_mcast_heq (P := P) (mayOperatorBarFiberRanks_sum X s k j).symm
      (mayOperatorBarFiberLabel X s k j z₂)).symm.trans
        ((heq_of_eq read.symm).trans hV))
  have hL₁' := native_orderedLabel_aligned (P := P) hQ L₁
    (fun n ↦ mcast (P := P) (hs n) (F n z)) J hL₁ hM
  have hL₁'' : HEq (orderedLabel (P := P) L₁ J)
      (orderedLabel (P := P) (fun n ↦ mcast (P := P) (hs n) (F n z)) J) :=
    (native_mcast_heq hM _).symm.trans (heq_of_eq hL₁')
  exact native_label_product_aligned (P := P) hM ha
    ((native_mcast_heq (P := P) kEnd L₃).trans hL₃) hL₁''
    ((native_mcast_heq (P := P) kEnd L₂).trans hL₂) raw

end StableAdams.EvenPicardSpectrum.MayRectification

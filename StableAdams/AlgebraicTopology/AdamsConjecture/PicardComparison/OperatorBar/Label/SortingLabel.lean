module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.CompositeFiberRank
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.BlockFormula
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.BlockOrder
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.SortReindex
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.SortWordAction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.BlockWordAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SectionedFibrationClassification.PermCat StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.SequentialMappingCone.OperadicTensor
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMaySortLabel_total_rank {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let I := toNG (mayOperatorBarGradeAt X s 0)
    let P := selfEqDiscreteFixedSmash X
    let H := StableAdams.SectionedFibrationClassification.blk (a₀ := 0) e.down.1 0 (slotOrderIso _ j)
    P.grade (tensorFam (ptFam (P := P) I) (StableAdams.SectionedFibrationClassification.flat d.down.1 0 (ordList H))) =
      ((blkL e.down.1 j).map (nativeMaySlotRank X s₁)).sum := by
  intro s₁ d e I P H
  let β := α ≫ θ
  let J := blkL e.down.1 j
  let S := nativeMaySlotRank X s₁
  let R := nativeMaySlotRank X s
  let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := 0) d.down.1 0 H
  let B := fun i : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦
      fibL (fun k ↦ d.down.1 k.succ) i.succ
  let L := fibL (fun k ↦ (mayOperatorBarSkip X s (β.toOrderHom 0)).down.1 k.succ) j.succ
  obtain ⟨_, hG, _⟩ := sortLab_reindex_word (P := P) I d.down.1 d.down.2 e.down.1 e.down.2 j
  have hw : act w (J.flatMap B) = L :=
    (mayAct_blockOrder d.down.1 d.down.2 e.down.1 e.down.2 j).trans
      (nativeMayTwoStep_fiberList X θ α s j).symm
  have hsum : (L.map R).sum = (J.map S).sum :=
    ((mayOperatorBarFiberRank_target X β s j).trans (nativeMayTwoStep_targetRank X θ α s j).symm).trans
      (mayOperatorBarFiberRank_target X α s₁ j).symm
  exact (show _ = ((J.flatMap B).map R).sum from hG).trans
    ((((mayAct_perm_list w (J.flatMap B)).map R).sum_eq.symm.trans
      (congrArg (fun l ↦ (l.map R).sum) hw)).trans hsum)

def nativeMayActualSortLabel {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    SM X ((blkL e.down.1 j).map (nativeMaySlotRank X s₁)).sum := by
  intro s₁ e
  let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
  let I := toNG (mayOperatorBarGradeAt X s 0)
  let H := StableAdams.SectionedFibrationClassification.blk (a₀ := 0) e.down.1 0 (slotOrderIso _ j)
  exact mcast (nativeMaySortLabel_total_rank X θ α s j)
    (sortLab (P := selfEqDiscreteFixedSmash X) (I := I) d.down.1 H)

private theorem packed_list_retag {ι : Type} (Y : PtSSet.{0}) (R : ι → ℕ)
    (x : ∀ i, nativePowerValue Y (R i)) {L L' : List ι} (h : L = L') {k : ℕ}
    (e : (L'.map R).sum = k) :
    let e' : (L.map R).sum = k := (congrArg (fun l ↦ (l.map R).sum) h).trans e
    (e' ▸ packedPowerValue Y R x true L : nativePowerValue Y k) =
      e ▸ packedPowerValue Y R x true L' := by
  subst L'
  rfl

set_option maxHeartbeats 750000 in
theorem nativeMayActualSortLabel_action {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let β := α ≫ θ
    let B := fun i : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦
      fibL (fun k ↦ d.down.1 k.succ) i.succ
    let J := blkL e.down.1 j
    let L := fibL (fun k ↦ (mayOperatorBarSkip X s (β.toOrderHom 0)).down.1 k.succ) j.succ
    let R := nativeMaySlotRank X s
    let S := nativeMaySlotRank X s₁
    let hs : ∀ i, ((B i).map R).sum = S i := fun i ↦ mayOperatorBarFiberRank_target X θ s i
    let hm : (L.map R).sum = (J.map S).sum :=
      ((mayOperatorBarFiberRank_target X β s j).trans (nativeMayTwoStep_targetRank X θ α s j).symm).trans
        (mayOperatorBarFiberRank_target X α s₁ j).symm
    ∀ x : ∀ i, smallValue X (R i),
      let y : ∀ i, smallValue X (S i) := fun i ↦
        hs i ▸ packedPowerValue (smallPointed X) R x true (B i)
      nativeSmallLabelAct X (J.map S).sum (nativeMayActualSortLabel X θ α s j)
          (packedPowerValue (smallPointed X) S y true J) =
        hm ▸ packedPowerValue (smallPointed X) R x true L := by
  intro s₁ d e β B J L R S hs hm x y
  let I := toNG (mayOperatorBarGradeAt X s 0)
  let H := StableAdams.SectionedFibrationClassification.blk (a₀ := 0) e.down.1 0 (slotOrderIso _ j)
  let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := 0) d.down.1 0 H
  have hw : act w (J.flatMap B) = L :=
    (mayAct_blockOrder d.down.1 d.down.2 e.down.1 e.down.2 j).trans
      (nativeMayTwoStep_fiberList X θ α s j).symm
  have h := nativeSortWordAction X I d.down.1 d.down.2 e.down.1 e.down.2 j S x hs
    (nativeMaySortLabel_total_rank X θ α s j)
    ((congrArg (fun l ↦ (l.map R).sum) hw).trans hm)
  exact h.trans (packed_list_retag (smallPointed X) R x hw hm)

end StableAdams.EvenPicardSpectrum.MayRectification

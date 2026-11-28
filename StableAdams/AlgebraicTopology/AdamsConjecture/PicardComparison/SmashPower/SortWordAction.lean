module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Tuple
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.BlockFormula
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.SortReindex
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.BlockWordAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.PermCat StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SequentialMappingCone.OperadicTensor StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

set_option maxHeartbeats 520000 in
theorem nativeSortWordAction {m n k : ℕ} (I : NatGrade (Fin (m + 1)) 0)
    (d : Fin (m + 1) → Fin (n + 1)) (hd : d 0 = 0)
    (e : Fin (n + 1) → Fin (k + 1)) (he : e 0 = 0)
    (j : Fin k) (s : Fin n → ℕ) (x : ∀ i : Fin m, smallValue X (I i.succ)) :
    let P := selfEqDiscreteFixedSmash X
    let S := StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin (n + 1))) e 0 (slotOrderIso k j)
    let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := (0 : Fin (m + 1))) d 0 S
    let J := blkL e j
    let B := fun i : Fin n ↦ fibL (fun a ↦ d a.succ) i.succ
    let r := fun i : Fin m ↦ I i.succ
    let Y := smallPointed X
    ∀ (hs : ∀ i, ((B i).map r).sum = s i)
      (hS : P.grade (tensorFam (ptFam (P := P) I) (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S))) = (J.map s).sum)
      (hR : ((act w (J.flatMap B)).map r).sum = (J.map s).sum),
      let a : SM X (J.map s).sum := mcast (P := P) hS (sortLab d S)
      let z : ∀ i, smallValue X (s i) := fun i ↦ hs i ▸ packedPowerValue Y r x true (B i)
      nativeSmallLabelAct X (J.map s).sum a (packedPowerValue Y s z true J) =
        hR ▸ packedPowerValue Y r x true (act w (J.flatMap B)) := by
  intro P S w J B r Y hs hS hR a z
  let l := J.flatMap B
  let f : Fin m → P.Ob := ptFam (P := P) I ∘ slotOrderIso m
  have hf : ∀ i, P.grade (f i) = r i := fun i ↦ grade_ptFam (P := P) (slotOrderIso m i)
  obtain ⟨h, h', hw⟩ := sortLab_reindex_word (P := P) I d hd e he j
  let e₀ := h'.symm.trans hS
  let b := P.labelAt (wordVal (P := P.toPermCat) f w l) h
  have hc : (show SM X (J.map s).sum from mcast (P := P) e₀ b) = a :=
    (congrArg (mcast (P := P) e₀) hw).trans (mcast_trans h' e₀ (sortLab (P := P) d S))
  exact (congrArg (fun u ↦ nativeSmallLabelAct X (J.map s).sum u (packedPowerValue Y s z true J)) hc.symm).trans
    (nativeBlockWordLabel_read_retag X r s f hf J B w x hs h e₀ hR)

end StableAdams.EvenPicardSpectrum.MayRectification

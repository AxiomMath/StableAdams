module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamily
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.BlockFormula
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.BlockOrder
import StableAdams.CategoryTheory.Monoidal.Permutative.ShuffleArrowReindex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.PermCat
open StableAdams.SequentialMappingCone.OperadicTensor StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

set_option maxHeartbeats 450000 in
theorem sortLab_reindex_word {P : FixedSmashData.{u}} {m n k : ℕ}
    (I : NatGrade (Fin (m + 1)) 0)
    (d : Fin (m + 1) → Fin (n + 1)) (hd : d 0 = 0)
    (e : Fin (n + 1) → Fin (k + 1)) (he : e 0 = 0) (j : Fin k) :
    let S := StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin (n + 1))) e 0 (slotOrderIso k j)
    let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := (0 : Fin (m + 1))) d 0 S
    let l := (blkL e j).flatMap fun i ↦ fibL (fun a ↦ d a.succ) i.succ
    let a : Fin m → P.Ob := ptFam (P := P) I ∘ slotOrderIso m
    let r := fun a : Fin m ↦ I a.succ
    ∃ (h : P.morGrade (wordVal (P := P.toPermCat) a w l) = (l.map r).sum)
      (h' : P.grade (tensorFam (ptFam (P := P) I) (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S))) =
        (l.map r).sum),
      P.labelAt (wordVal (P := P.toPermCat) a w l) h = mcast h' (sortLab (P := P) d S) := by
  intro S w l a r
  have hS : ordList S = (blkL e j).map (slotOrderIso n) := mayOrdList_block e he j
  have hf : StableAdams.SectionedFibrationClassification.flat d 0 (ordList S) = l.map (slotOrderIso m) := by
    rw [hS]
    exact mayFlat_blockOrder d hd (blkL e j)
  have hw : wordVal (P := P.toPermCat) (ptFam (P := P) I) w (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S)) =
      wordVal (P := P.toPermCat) a w l :=
    (congrArg (wordVal (P := P.toPermCat) (ptFam (P := P) I) w) hf).trans
      (wordVal_reindex (ptFam (P := P) I) (slotOrderIso m) w l)
  have h' : P.grade (tensorFam (ptFam (P := P) I) (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S))) =
      (l.map r).sum := by
    rw [FixedSmashData.grade_tensorFam, hf, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun i _ ↦ grade_ptFam (P := P) (slotOrderIso m i))
  let h₀ := grade_wordVal (P := P) (ptFam (P := P) I) w (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S))
  let h := (congrArg P.morGrade hw).symm.trans (h₀.trans h')
  refine ⟨h, h', ?_⟩
  change P.labelAt (wordVal (P := P.toPermCat) a w l) h = mcast h'
    (P.labelAt (wordVal (P := P.toPermCat) (ptFam (P := P) I) w (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S))) h₀)
  exact (P.labelAt_congr hw.symm h (h₀.trans h')).trans
    (labelAt_mcast _ h₀ h' (h₀.trans h'))

end StableAdams.EvenPicardSpectrum.MayRectification

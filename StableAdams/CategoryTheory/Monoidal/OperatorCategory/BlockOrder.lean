module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LabelledFamily
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.FiberList
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SequentialMappingCone.OperadicTensor StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem mayOrdList_block {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (hd : d 0 = 0)
    (j : Fin n) :
    ordList (StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin (m + 1))) d 0 (slotOrderIso n j)) =
      (fibL (fun i ↦ d i.succ) j.succ).map (slotOrderIso m) := by
  let d' : pointed m ⟶ pointed n := ⟨d, hd⟩
  exact (ordered_fiber_list d' j).trans
    (congrArg (fun l ↦ l.map (slotOrderIso m)) (mayFiberList_eq_fibL d' j))

theorem mayFlat_blockOrder {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (hd : d 0 = 0)
    (l : List (Fin n)) :
    StableAdams.SectionedFibrationClassification.flat (a₀ := (0 : Fin (m + 1))) d 0 (l.map (slotOrderIso n)) =
      (l.flatMap fun i ↦ fibL (fun j ↦ d j.succ) i.succ).map (slotOrderIso m) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, StableAdams.SectionedFibrationClassification.flat_cons, List.flatMap_cons, List.map_append,
      mayOrdList_block d hd i, ih]

theorem mayAct_blockOrder {m n k : ℕ}
    (d : Fin (m + 1) → Fin (n + 1)) (hd : d 0 = 0)
    (e : Fin (n + 1) → Fin (k + 1)) (he : e 0 = 0) (j : Fin k) :
    act (StableAdams.SectionedFibrationClassification.sortWord (a₀ := (0 : Fin (m + 1))) d 0
      (StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin (n + 1))) e 0 (slotOrderIso k j)))
      ((blkL e j).flatMap fun i ↦ fibL (fun k ↦ d k.succ) i.succ) =
      fibL (fun i ↦ e (d i.succ)) j.succ := by
  let S := StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin (n + 1))) e 0 (slotOrderIso k j)
  let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := (0 : Fin (m + 1))) d 0 S
  have h := StableAdams.SectionedFibrationClassification.act_sortWord (a₀ := (0 : Fin (m + 1))) (d := d) (b₀ := 0) S
  change act w (StableAdams.SectionedFibrationClassification.flat d 0 (ordList S)) = ordList (pullback d 0 S) at h
  have hS : ordList S = (blkL e j).map (slotOrderIso n) := mayOrdList_block e he j
  rw [hS, mayFlat_blockOrder d hd, act_map] at h
  have hcomp : pullback d 0 S =
      StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin (m + 1))) (e ∘ d) 0 (slotOrderIso k j) :=
    (pullback_comp e he (single (slotOrderIso k j))).symm
  rw [hcomp, mayOrdList_block (e ∘ d) (show e (d 0) = 0 from (congrArg e hd).trans he) j] at h
  exact List.map_injective_iff.mpr (slotOrderIso m).injective h

end StableAdams.EvenPicardSpectrum.MayRectification

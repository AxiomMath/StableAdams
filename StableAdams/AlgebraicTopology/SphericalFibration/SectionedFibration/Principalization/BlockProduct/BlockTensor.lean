module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockQuotient
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.ListTensor
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.OrderedTensorSection
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.BlockOrder
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.FiniteOrderedTensor
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.WordPoint
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.OrderedTreeTensor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable (X : SmashPow.PtSSet.{u}) {n m : ℕ}
  (d : Fin (n + 1) → Fin (m + 1)) (I : Fin (n + 1) → ℕ)
  (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)

def blockTuple (v : ∀ a : {a : Fin (n + 1) // a ≠ 0}, RV X (I a.val)) :
    Fobj (realizedFactors X (fun i ↦ I i.succ)) (blockSubset d s) :=
  fun j ↦ v ⟨j.val.succ, Fin.succ_ne_zero _⟩

theorem blockTensor_list
    (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a)
    (v : ∀ a : {a : Fin (n + 1) // a ≠ 0}, RV X (I a.val)) :
    (⟨∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a,
      blockTensor d I s hd hs hp X (blockTuple X d I s v)⟩ : GV X) =
      listTensor X (fun a : {a : Fin (n + 1) // a ≠ 0} ↦ I a.val)
        v (ordList (blockSubset d s)) := by
  let := blockPos_nonempty d I s hd hs hp
  unfold blockTensor
  rw [sigma_rankCast, finiteOrderedTensor_list]
  change listTensor X (fun j : BlockPos d I s ↦ I (blockPosIndex d I s j).val)
    (fun j ↦ v (blockPosIndex d I s j)) (Finset.univ.sort (· ≤ ·)) = _
  exact (listTensor_map X (fun a : {a : Fin (n + 1) // a ≠ 0} ↦ I a.val)
    v (blockPosIndex d I s) _).symm.trans
      ((congrArg (listTensor X (fun a : {a : Fin (n + 1) // a ≠ 0} ↦ I a.val) v)
        (blockPos_sorted d I s hd hs)).trans
          (listTensor_filter_positive X _ v _))

theorem blockQuotient_list
    (v : ∀ a : {a : Fin (n + 1) // a ≠ 0}, RV X (I a.val)) :
    (⟨∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a,
      blockQuotient d I s hd hs X (blockTuple X d I s v)⟩ : GV X) =
      listTensor X (fun a : {a : Fin (n + 1) // a ≠ 0} ↦ I a.val)
        v (ordList (blockSubset d s)) := by
  by_cases hp : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a
  · rw [blockQuotient_positive d I s hd hs X hp]
    exact blockTensor_list X d I s hd hs hp v
  · have hz : (∑ a ∈ Finset.univ.filter (fun a ↦ d a = s), I a) = 0 :=
      Nat.eq_zero_of_not_pos hp
    have hempty : (ordList (blockSubset d s)).filter (fun a ↦ 0 < I a.val) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha, hpos⟩ := List.mem_filter.mp ha
      have hda : d a.val = s := by
        rcases mem_pointedFibre.mp (mem_ordList.mp ha) with h | h
        · exact (a.property h).elim
        · exact h
      have hi : I a.val = 0 := (Finset.sum_eq_zero_iff.mp hz) a.val
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩)
      exact (Nat.ne_of_gt (of_decide_eq_true hpos)) hi
    rw [blockQuotient_zero d I s hd hs X hz, ← listTensor_filter_positive,
      hempty]
    exact congrArg (fun k ↦ (⟨k, rpt X k⟩ : GV X)) hz

end StableAdams.PrincipalizationUnitCorrection

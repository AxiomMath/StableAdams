module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.BlockPositions
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.OrderedTensorSection
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection

variable {n m : ℕ} (d : Fin (n + 1) → Fin (m + 1)) (I : Fin (n + 1) → ℕ)
  (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)

def blockPosIndex (j : BlockPos d I s) : {a : Fin (n + 1) // a ≠ 0} :=
  ⟨j.val.val.succ, Fin.succ_ne_zero _⟩

theorem blockPosIndex_strictMono : StrictMono (blockPosIndex d I s) := by
  intro a b h
  exact Fin.succ_lt_succ_iff.mpr h

include hd hs in
theorem blockPos_sorted :
    (Finset.univ.sort (· ≤ ·)).map (blockPosIndex d I s) =
      (ordList (blockSubset d s)).filter (fun a ↦ 0 < I a.val) := by
  have h₁ : ((Finset.univ.sort (· ≤ ·)).map (blockPosIndex d I s)).SortedLT :=
    (List.pairwise_map.mpr
      ((Finset.univ.sortedLT_sort).pairwise.imp
        (fun h ↦ blockPosIndex_strictMono d I s h))).sortedLT
  have h₂ : ((ordList (blockSubset d s)).filter (fun a ↦ 0 < I a.val)).SortedLT :=
    ((Finset.sortedLT_sort _).pairwise.filter _).sortedLT
  apply h₁.eq_of_mem_iff h₂
  intro a
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and,
    List.mem_filter, decide_eq_true_eq, mem_ordList]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.val.property, blockPos_grade_pos d I s j⟩
  · rintro ⟨ha, hpos⟩
    have hda : d a.val = s := by
      rcases mem_pointedFibre.mp ha with h | h
      · exact (a.property h).elim
      · exact h
    let t : {j // j ∈ blockPositive d I s} :=
      ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda, hpos⟩⟩
    refine ⟨(blockPosEquiv d I s hd hs).symm t, ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : {j // j ∈ blockPositive d I s} ↦ z.val)
      ((blockPosEquiv d I s hd hs).apply_symm_apply t)

end StableAdams.PrincipalizationUnitCorrection

module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.RealizedFactors
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.PositiveCoordinates
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n m : ℕ} (d : Fin (n + 1) → Fin (m + 1)) (I : Fin (n + 1) → ℕ)
  (s : Fin (m + 1)) (hd : d 0 = 0) (hs : s ≠ 0)

abbrev BlockPos := PosCrd (blockSubset d s) (blockPositive d I s)

def blockPosEquiv : BlockPos d I s ≃ {j // j ∈ blockPositive d I s} where
  toFun j := ⟨j.val.val.succ, j.property⟩
  invFun j :=
    let hj : j.val ≠ 0 := by
      intro h
      exact blockPositive_nonzero d I s hd hs (h ▸ j.property)
    ⟨⟨j.val.pred hj, by
        rw [Fin.succ_pred]
        exact blockPositive_subset d I s j.property⟩, by
      change (j.val.pred hj).succ ∈ blockPositive d I s
      rw [Fin.succ_pred]
      exact j.property⟩
  left_inv j := by apply Subtype.ext; apply Subtype.ext; dsimp; simp only [Fin.pred_succ]
  right_inv j := by apply Subtype.ext; dsimp; simp only [Fin.succ_pred]

include hd hs in
theorem blockPos_nonempty
    (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a => d a = s), I a) :
    Nonempty (BlockPos d I s) := by
  obtain ⟨a, ha, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨(blockPosEquiv d I s hd hs).symm
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2, Nat.pos_of_ne_zero hi⟩⟩⟩

theorem blockPos_grade_pos (j : BlockPos d I s) : 0 < I j.val.val.succ :=
  (Finset.mem_filter.1 j.property).2.2

include hd hs in
theorem blockPos_grade_sum :
    (∑ j : BlockPos d I s, I j.val.val.succ) =
      ∑ a ∈ Finset.univ.filter (fun a => d a = s), I a := by
  classical
  calc
    _ = ∑ a : {j // j ∈ blockPositive d I s}, I a.val :=
      Fintype.sum_equiv (blockPosEquiv d I s hd hs) _ _ (fun _ => rfl)
    _ = ∑ a ∈ blockPositive d I s, I a := Finset.sum_coe_sort _ _
    _ = _ := Finset.sum_subset
      (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2.1⟩)
      (fun a ha hna => by
        by_contra h
        exact hna (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2,
          Nat.pos_of_ne_zero h⟩))

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})

theorem block_zero_factor (j : Crd (blockSubset d s))
    (hj : j.val.succ ∉ blockPositive d I s) :
    Subsingleton ((realizedFactors X (fun i => I i.succ)).Y j.val) := by
  apply realizedFactors_zero X (fun i => I i.succ) j.val
  have hjs : d j.val.succ = s := by
    rcases mem_pointedFibre.1 j.property with h | h
    · exact False.elim (Fin.succ_ne_zero _ h)
    · exact h
  by_contra h
  exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjs, Nat.pos_of_ne_zero h⟩)

end StableAdams.SectionedSmashFibration

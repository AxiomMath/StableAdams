module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpaceTruncation
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Topology.RelCWComplex Set Metric
open TauCeti StableAdams.ArithmeticFractureSquare.AbelianPresentation
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.HigherEM

/-- The cells of dimension at most one in the chosen CW model of K(A,m+2)
form exactly its distinguished point. -/
theorem skeletonLT_two_KA (A : Type*) [AddCommGroup A] (m : ℕ) :
    (skeletonLT (univ : Set (KA A m)) 2 : Set (KA A m)) = {kPt A m} := by
  ext x
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨d, hd, j, z, hz, rfl⟩
    let e := killHomotopyGroupsCWComplexCellEquiv (m+3) (MTop A m) (presPt A m) (isEmpty_presCell_gt A m) d
    obtain ⟨i, rfl⟩ := e.symm.surjective j
    rcases i with i | i
    · have hp := congrFun (coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl (m+3)
        (MTop A m) (presPt A m) (isEmpty_presCell_gt A m) d i) z
      apply hp.trans
      apply congrArg (kIncl A m)
      apply (mem_skeletonLT_pres A m (k := 2) (by decide) (by exact_mod_cast (by omega : 2 ≤ m+2)) _).1
      exact CWComplex.mem_skeletonLT_iff.2 ⟨d, hd, i, z, hz, rfl⟩
    · have h : d < 2 := by exact_mod_cast hd
      exact (isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι (m+3)
        (MTop A m) (presPt A m) (by omega : d ≤ m+3)).false i |>.elim
  · rintro rfl
    obtain ⟨j,hj⟩ := exists_zero_cell_kPt A m
    exact ⟨0, by decide, j, 0, by simp, hj⟩

end StableAdams.ArithmeticFractureSquare.HigherEM

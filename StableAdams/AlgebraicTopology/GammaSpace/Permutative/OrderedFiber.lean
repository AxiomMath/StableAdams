module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.NonBasepoint
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.OrderedTensorSection
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open CategoryTheory

namespace StableAdams.SequentialMappingCone.OperadicTensor

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

def slotOrderIso (n : ℕ) : Fin n ≃o Slot n where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun i := i.1.pred i.2
  left_inv i := Fin.pred_succ i
  right_inv i := Subtype.ext (Fin.succ_pred i.1 i.2)
  map_rel_iff' := by intro i j; exact Fin.succ_le_succ_iff

@[simp] theorem slotOrderIso_val {n : ℕ} (i : Fin n) :
    (slotOrderIso n i).1 = i.succ := rfl

def fiberList {m n : ℕ} (α : pointed m ⟶ pointed n) (j : Fin n) : List (Fin m) :=
  (Finset.univ.filter fun i ↦ α.1 i.succ = j.succ).sort (· ≤ ·)

@[simp] theorem mem_fiberList {m n : ℕ} (α : pointed m ⟶ pointed n) (j : Fin n)
    (i : Fin m) : i ∈ fiberList α j ↔ α.1 i.succ = j.succ := by
  simp [fiberList]

theorem ordered_fiber_list {m n : ℕ} (α : pointed m ⟶ pointed n) (j : Fin n) :
    ordList (pullback (a₀ := (0 : Fin (m + 1))) α.1 0 (single (slotOrderIso n j))) =
      (fiberList α j).map (slotOrderIso m) := by
  have hleft : (ordList (pullback (a₀ := (0 : Fin (m + 1))) α.1 0 (single (slotOrderIso n j)))).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  have hright : ((fiberList α j).map (slotOrderIso m)).Pairwise (· ≤ ·) :=
    List.Pairwise.map (slotOrderIso m) (fun _ _ h ↦ (slotOrderIso m).monotone h)
      (Finset.pairwise_sort _ _)
  apply List.Perm.eq_of_pairwise' hleft hright
  apply List.perm_of_nodup_nodup_toFinset_eq (ordList_nodup _)
    ((Finset.sort_nodup _ _).map (slotOrderIso m).injective)
  ext k
  simp only [List.mem_toFinset, mem_ordList, mem_pullback, single, Finset.mem_insert,
    Finset.mem_singleton, List.mem_map]
  constructor
  · rintro (h | ⟨h, hn⟩)
    · exact (k.2 h).elim
    · rcases h with h | h
      · exact (hn h).elim
      · refine ⟨(slotOrderIso m).symm k, ?_, (slotOrderIso m).apply_symm_apply k⟩
        apply (mem_fiberList α j _).mpr
        change α.1 ((slotOrderIso m ((slotOrderIso m).symm k)).1) = j.succ
        rw [(slotOrderIso m).apply_symm_apply]
        exact h
  · rintro ⟨i, hi, rfl⟩
    have hi' := (mem_fiberList α j i).mp hi
    exact Or.inr ⟨Or.inr hi', hi' ▸ Fin.succ_ne_zero j⟩

end

end StableAdams.SequentialMappingCone.OperadicTensor

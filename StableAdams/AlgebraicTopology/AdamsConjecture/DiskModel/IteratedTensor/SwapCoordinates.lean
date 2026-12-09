module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegSwap
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.FusionReindexing
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.FramedComparison.Fusion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positions of the concatenation coordinates and of the block-exchange permutation

* `offN`, **`concatIdx_val`**: the position of a concatenation coordinate is its block offset plus its index;
* `concatIdx_eq_of_val`: coordinates are determined by their positions (`concatIdx_surjective`);
* **`swPerm_val`**: the explicit positions of the coordinate permutation `swPerm` (`blockSwap_val`,
  `Equiv.Perm.val_blockSum₂`).
-/

open StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- The block offsets of the concatenation. -/
def offN : (n : ℕ) → (e : Fin (n + 1) → ℕ) → Fin (n + 1) → ℕ
  | 0, _, _ => 0
  | n + 1, e, b => Fin.cases 0 (fun c => e 0 + 1 + offN n (Fin.tail e) c) b

theorem offN_zero : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ), offN n e 0 = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **The position of a concatenation coordinate.** -/
theorem concatIdx_val : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (k : Fin (gradeN n e + 1)),
    offN n e (concatIdx n e k).1 + ((concatIdx n e k).2 : ℕ) = (k : ℕ)
  | 0, _, k => by show 0 + (k : ℕ) = k; omega
  | n + 1, e, k => by
    refine Fin.addCases (m := e 0 + 1) (n := gradeN n (Fin.tail e) + 1)
      (motive := fun k : Fin (e 0 + 1 + (gradeN n (Fin.tail e) + 1)) =>
        offN (n + 1) e (concatIdx (n + 1) e k).1 + ((concatIdx (n + 1) e k).2 : ℕ) = (k : ℕ))
      (fun i => ?_) (fun j => ?_) k
    · rw [concatIdx_castAdd]
      show 0 + (i : ℕ) = i
      omega
    · rw [concatIdx_natAdd]
      have ih := concatIdx_val n (Fin.tail e) j
      show e 0 + 1 + offN n (Fin.tail e) (concatIdx n (Fin.tail e) j).1 + ((concatIdx n (Fin.tail e) j).2 : ℕ) =
        e 0 + 1 + (j : ℕ)
      omega

/-- Coordinates are determined by their positions. -/
theorem concatIdx_eq_of_val (n : ℕ) (e : Fin (n + 1) → ℕ) (p q : Σ b : Fin (n + 1), Fin (e b + 1))
    (h : offN n e p.1 + (p.2 : ℕ) = offN n e q.1 + (q.2 : ℕ)) : p = q := by
  obtain ⟨kp, rfl⟩ := concatIdx_surjective n e p
  obtain ⟨kq, rfl⟩ := concatIdx_surjective n e q
  rw [concatIdx_val, concatIdx_val] at h
  rw [Fin.ext h]

variable {n : ℕ}

theorem blockSwap_val' (a b : ℕ) (k : Fin (a + 1 + (b + 1))) :
    ((blockSwap (a + 1) (b + 1) k : Fin (a + 1 + (b + 1))) : ℕ) =
      if (k : ℕ) < b + 1 then (k : ℕ) + (a + 1) else if (k : ℕ) < a + 1 + (b + 1) then (k : ℕ) - (b + 1) else k := by
  have hk : (k : ℕ) < a + 1 + (b + 1) := k.isLt
  rw [blockSwap_val]
  split_ifs <;> omega

theorem swPerm3_val (a b g : ℕ) (k : Fin (a + 1 + (b + 1 + (g + 1)))) :
    ((swPerm3 a b g k : Fin (a + 1 + (b + 1 + (g + 1)))) : ℕ) =
      if (k : ℕ) < b + 1 then (k : ℕ) + (a + 1) else if (k : ℕ) < a + 1 + (b + 1) then (k : ℕ) - (b + 1) else k := by
  unfold swPerm3
  rw [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Equiv.Perm.val_blockSum₂]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.Perm.coe_one, id_eq]
  split_ifs with h1 h2 h3 <;> (try rw [blockSwap_val]) <;> (try split_ifs) <;> first | omega | simp_all

/-- **The positions of the block-exchange permutation.** -/
theorem swPerm_val : ∀ (n : ℕ) (e : Fin (n + 2) → ℕ) (k : Fin (gradeN (n + 1) e + 1)),
    ((swPerm n e k : Fin (gradeN (n + 1) e + 1)) : ℕ) =
      if (k : ℕ) < e 1 + 1 then (k : ℕ) + (e 0 + 1)
      else if (k : ℕ) < e 0 + 1 + (e 1 + 1) then (k : ℕ) - (e 1 + 1) else k
  | 0, e, k => blockSwap_val' (e 0) (e 1) k
  | m + 1, e, k => swPerm3_val (e 0) (e 1) (gradeN m (fun i => e i.succ.succ)) k

theorem offN_succ_zero (n : ℕ) (e : Fin (n + 2) → ℕ) : offN (n + 1) e (0 : Fin (n + 1)).succ = e 0 + 1 := by
  show e 0 + 1 + offN n (Fin.tail e) 0 = e 0 + 1
  rw [offN_zero]

end StableAdams.ArithmeticFractureSquare.Coherent

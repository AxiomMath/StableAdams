module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.ShiftedUnitary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level transport of identities

* **`telUnitV_sId`**, **`shiftV_sId`**: identities are transported to identities
  (`shiftV (sId (m, n)) k = idV (m + (k − n))`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

theorem telUnitV_sId (a : ℕ × ℕ) : telUnitV (sId a) = idV a.1 := by
  funext k l
  change (if l < a.1 then idV a.1 k l else (0 : ℕ → ℕ → ℂ) k (l - a.1 + a.2)) = idV a.1 k l
  split_ifs with hl
  · rfl
  · simp only [Pi.zero_apply, idV]; rw [ite_eq_right (by omega)]

theorem shiftV_sId (a : ℕ × ℕ) (k : ℕ) : shiftV (sId a) k = idV (a.1 + (k - a.2)) := by
  unfold shiftV
  change blk2 a.1 a.1 (telUnitV (sId a)) (idV (k - a.2)) = _
  rw [telUnitV_sId, ← idV_add_eq_blk2]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.GroupAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The flip permutation and the permutation of a symmetry label

* `flipPerm`: the permutation of `Fin (i + j)` exchanging the two blocks;
* `ParSig A`: the permutation of a symmetry label is the flip — a property of the data `D`.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- The flip permutation `Fin (i + j) → Fin (i + j)` exchanging the two blocks: the inverse of the
block swap `σ_{i,j}`. -/
abbrev flipPerm (i j : ℕ) : Equiv.Perm (Fin (i + j)) := (Equiv.Perm.blockSwap i j)⁻¹

lemma flipPerm_eq (i j : ℕ) :
    flipPerm i j = (finCongr (Nat.add_comm i j)).trans finAddFlip.symm := by
  rw [flipPerm, inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one]
  refine Equiv.ext fun k => ?_
  obtain ⟨r, rfl⟩ : ∃ r, k = (finCongr (Nat.add_comm i j)).symm (finAddFlip r) :=
    ⟨finAddFlip.symm (finCongr (Nat.add_comm i j) k), by simp⟩
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  rw [Equiv.Perm.val_blockSwap]
  induction r using Fin.addCases with
  | left a => simp [finAddFlip_apply_castAdd, a.2, Nat.add_comm]
  | right b => simp [finAddFlip_apply_natAdd]

variable {D : GradedTopData} (A : ParAct D)

/-- The permutation of a symmetry label is the flip. -/
structure ParSig : Prop where
  ρ_sig : ∀ i j (x : D.X i) (y : D.X j), A.ρ (i + j) (D.sig i j x y) = flipPerm i j

end StableAdams.ArithmeticFractureSquare.Coherent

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

/-- The flip permutation `Fin (i + j) → Fin (i + j)` exchanging the two blocks. -/
def flipPerm (i j : ℕ) : Equiv.Perm (Fin (i + j)) := (finCongr (Nat.add_comm i j)).trans finAddFlip.symm

variable {D : GradedTopData} (A : ParAct D)

/-- The permutation of a symmetry label is the flip. -/
structure ParSig : Prop where
  ρ_sig : ∀ i j (x : D.X i) (y : D.X j), A.ρ (i + j) (D.sig i j x y) = flipPerm i j

end StableAdams.ArithmeticFractureSquare.Coherent
